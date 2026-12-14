#!/usr/bin/env python3
"""Audit-coverage check: is every headline theorem of each Lean package in its axiom audit?

Each package's axiom audit (`#print axioms` lines checked in CI) is a hand-kept list, so a new
headline theorem could be added without ever being audited. This script lists every top-level
`theorem` / `lemma` declaration of each package (full names formed from `namespace` / `end`),
compares them with the names that the package's audit prints, and enforces the policy below.

Policy (Brief 126): **headline**. Strict coverage (every theorem audited) is not practical: on
main 7dc717b the three packages declare 5,859 theorems against 591 audit lines, most of the rest being
generated certificate chunks (Xi5: about 4,100) and lemmas (`python3 scripts/audit_coverage.py
--report` prints today's counts). A theorem is a *headline* theorem, and must be audited, when

  * its name (full, or its last components, e.g. `odd_covering_lcm_ge_6891885` for
    `Erdos7.odd_covering_lcm_ge_6891885`) appears in backticks in the package's README or in
    the root README.md, or
  * the line `-- AUDIT` appears in the comment/attribute block just above its declaration
    (the marker this script introduces; nothing else is needed to opt a theorem in).

What counts as a package's audit:
  root        the eight names in the `for t in ...` loop of .github/workflows/build.yml
              (ErdosStraus.<t>, checked 8/8 in CI). The `#print axioms` lines at the end of
              ErdosStraus.lean are printed in CI but not checked; they are reported, not counted.
  optimality  optimality/Audit.lean (covers Optimality/, Density/ and the Xi5 modules it imports), plus
              the `#print axioms` lines inside optimality/Xi5/ (full names only), which the xi5
              workflow checks in its build log (no sorryAx; at least 5 standard-axiom lines)
  erdos7      erdos7/Audit.lean
  range       RangeAudit.lean (the ErdosStrausRange library, Briefs 128, 142, 149; scripts/audit_range.sh)
Challenge.lean is skipped: it is the statement file (its eight `sorry`s are by design).

Exit status: 0 if every headline theorem is audited, 1 otherwise (the missing names are listed),
2 on a usage or parse error.

  python3 scripts/audit_coverage.py            # check (CI)
  python3 scripts/audit_coverage.py --report   # counts per package, plus the check
  python3 scripts/audit_coverage.py --all-missing PKG   # every unaudited theorem of PKG
  python3 scripts/audit_coverage.py --strict erdos7     # strict policy for one package
  python3 scripts/audit_coverage.py --self-test
Python 3, standard library only. Lean parsing is lexical (comments, strings, namespace/section/
end scopes, modifiers); it does not run Lean.
"""

from __future__ import annotations

import argparse
import os
import re
import sys
import tempfile
import time
from dataclasses import dataclass, field

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))

# ---------------------------------------------------------------------------------------------
# Lean lexing


def strip_comments(src: str) -> tuple[str, set[int]]:
    """Blank out comments and string literals, keeping newlines (so line numbers survive).

    Returns the stripped text and the set of 0-based line numbers that carry a `-- AUDIT` marker.
    Block comments nest, as in Lean.
    """
    out = []
    markers: set[int] = set()
    i, n, line, depth = 0, len(src), 0, 0
    while i < n:
        c = src[i]
        if depth:
            if src.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif src.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                if c == "\n":
                    line += 1
                out.append("\n" if c == "\n" else " ")
                i += 1
            continue
        if src.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            if re.match(r"--\s*AUDIT\b", src[i:j]):
                markers.add(line)
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            seg = src[i:j + 1]
            line += seg.count("\n")
            out.append("".join("\n" if ch == "\n" else " " for ch in seg))
            i = j + 1
        elif c == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'!?.")):
            m = re.match(r"'(\\.|[^'\\\n])'", src[i:])  # char literal; otherwise a prime
            if m:
                out.append(" " * len(m.group(0)))
                i += len(m.group(0))
            else:
                out.append(c)
                i += 1
        else:
            if c == "\n":
                line += 1
            out.append(c)
            i += 1
    return "".join(out), markers


MODIFIERS = r"(?:(?:private|protected|public|noncomputable|nonrec|unsafe|partial)\s+)*"
ATTRS = r"(?:@\[[^\]]*\]\s*)*"
PREFIX = r"(?:(?:open|set_option)\b[^\n]*?\bin\s+)*"
DECL_RE = re.compile(r"^\s*" + PREFIX + ATTRS + r"(?P<mods>" + MODIFIERS + r")"
                     r"(?P<kw>theorem|lemma)\s+(?P<name>[^\s(:{\[⦃]+)")
NS_RE = re.compile(r"^\s*namespace\s+(?P<name>\S+)")
SEC_RE = re.compile(r"^\s*" + ATTRS + MODIFIERS + r"section\b(?:\s+(?P<name>\S+))?")
MUTUAL_RE = re.compile(r"^\s*mutual\b")
END_RE = re.compile(r"^\s*end\b(?:\s+(?P<name>[^\s-]+))?")
DECL_START_RE = re.compile(r"^\s*(?:@\[|(?:private|protected|public|noncomputable|theorem|lemma|def|"
                           r"abbrev|instance|example|structure|inductive|class)\b)")


@dataclass
class Decl:
    name: str
    file: str
    line: int  # 1-based
    marked: bool = False


@dataclass
class Scan:
    decls: list[Decl] = field(default_factory=list)
    private: int = 0
    warnings: list[str] = field(default_factory=list)


def scan_file(path: str, rel: str, scan: Scan) -> None:
    with open(path, encoding="utf-8") as f:
        src = f.read()
    text, markers = strip_comments(src)
    lines = text.split("\n")
    stack: list[tuple[str, list[str]]] = []  # (kind, namespace components)
    pending_marker = False
    for ln, raw in enumerate(lines):
        if ln in markers:
            pending_marker = True
        if not raw.strip():
            continue
        m = DECL_RE.match(raw)
        if m:
            name = m.group("name")
            if "private" in m.group("mods").split():
                scan.private += 1
            else:
                ns = [c for _, comps in stack for c in comps]
                full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(ns + [name])
                scan.decls.append(Decl(full, rel, ln + 1, pending_marker))
            pending_marker = False
            continue
        if NS_RE.match(raw):
            stack.append(("namespace", NS_RE.match(raw).group("name").split(".")))
        elif SEC_RE.match(raw):
            stack.append(("section", []))
        elif MUTUAL_RE.match(raw):
            stack.append(("mutual", []))
        elif END_RE.match(raw):
            nm = END_RE.match(raw).group("name")
            if not stack:
                scan.warnings.append(f"{rel}:{ln + 1}: `end` with no open scope")
                continue
            kind, comps = stack.pop()
            if kind == "namespace" and nm and nm.split(".") != comps:
                scan.warnings.append(f"{rel}:{ln + 1}: `end {nm}` closes namespace {'.'.join(comps)}")
        elif pending_marker and not DECL_START_RE.match(raw):
            pass  # a marker carries over attribute lines; anything else keeps it until the next decl
    if any(k == "namespace" for k, _ in stack):
        pass  # a file may leave its namespace open; Lean allows it at end of file


def lean_files(base: str, entries: list[str]) -> list[str]:
    out = []
    for e in entries:
        p = os.path.join(base, e)
        if os.path.isfile(p):
            out.append(e)
        elif os.path.isdir(p):
            for dp, dns, fns in os.walk(p):
                dns[:] = sorted(d for d in dns if d != ".lake")
                for fn in sorted(fns):
                    if fn.endswith(".lean"):
                        out.append(os.path.relpath(os.path.join(dp, fn), base))
    return out


# ---------------------------------------------------------------------------------------------
# Audits and headlines

PRINT_RE = re.compile(r"^\s*#print\s+axioms\s+(\S+)", re.M)
OPEN_RE = re.compile(r"^\s*open\s+([^\n]+)", re.M)
BACKTICK_RE = re.compile(r"`([A-Za-z_][\w'.!?₀-₉]*)`")


def audit_names_from_lean(path: str) -> tuple[list[str], list[str]]:
    with open(path, encoding="utf-8") as f:
        text, _ = strip_comments(f.read())
    opens = [w for line in OPEN_RE.findall(text) for w in line.split() if w != "in"]
    return PRINT_RE.findall(text), opens


def audit_names_from_build_yml(path: str) -> list[str]:
    with open(path, encoding="utf-8") as f:
        y = f.read()
    m = re.search(r"for t in ([^;]+); do\s*\n\s*echo \"#print axioms ([\w.]+)\.\$t\"", y)
    if not m:
        raise SystemExit(f"audit_coverage: cannot find the audit loop in {path}")
    return [f"{m.group(2)}.{t}" for t in m.group(1).split()]


def resolve(name: str, declared: set[str], opens: list[str]) -> str | None:
    if name in declared:
        return name
    for o in opens:
        if f"{o}.{name}" in declared:
            return f"{o}.{name}"
    return None


def headline_tokens(readmes: list[str]) -> set[str]:
    toks: set[str] = set()
    for r in readmes:
        if os.path.isfile(r):
            with open(r, encoding="utf-8") as f:
                toks.update(BACKTICK_RE.findall(f.read()))
    return toks


def suffix_index(names: set[str]) -> dict[str, set[str]]:
    idx: dict[str, set[str]] = {}
    for d in names:
        parts = d.split(".")
        for k in range(len(parts)):
            idx.setdefault(".".join(parts[k:]), set()).add(d)
    return idx


@dataclass
class Package:
    key: str
    sources: list[str]          # files/dirs relative to the repo root
    readme: str | None
    audit_lean: str | None = None
    audit_build_yml: str | None = None
    shown_lean: str | None = None  # #print lines printed but not checked
    inline_audit: list[str] = field(default_factory=list)  # dirs whose in-file #print lines a workflow checks
    skip: tuple[str, ...] = ()
    extra_audit: list[str] = field(default_factory=list)  # further audit files checked in CI


PACKAGES = [
    Package("root", ["ErdosStraus.lean", "ErdosStraus", "Solution.lean"], None,
            audit_build_yml=".github/workflows/build.yml", shown_lean="ErdosStraus.lean",
            extra_audit=["RootAudit.lean"]),
    Package("optimality", ["optimality/Optimality.lean", "optimality/Optimality", "optimality/Density.lean",
                           "optimality/Density", "optimality/Xi5.lean", "optimality/Xi5"],
            "optimality/README.md", audit_lean="optimality/Audit.lean", inline_audit=["optimality/Xi5"]),
    Package("erdos7", ["erdos7/Erdos7.lean", "erdos7/Erdos7"], "erdos7/README.md",
            audit_lean="erdos7/Audit.lean"),
    # Briefs 128, 142, 149: the range library (a separate, non-default lean_lib of the root package; heavy kernel checks).
    # Its retired chains (10⁷, 10¹⁰) are in attic/, which no package scans.
    Package("range", ["ErdosStrausRange"], None, audit_lean="RangeAudit.lean"),
]


@dataclass
class Result:
    pkg: str
    files: int
    theorems: int
    private: int
    audited_names: int
    audited_declared: int
    unresolved_audit: list[str]
    inline_added: int
    missing_all: list[Decl]
    headline: list[Decl]
    missing_headline: list[Decl]
    shown_only: list[str]
    warnings: list[str]
    strict: bool = False


def check_package(base: str, p: Package, strict: bool = False) -> Result:
    files = lean_files(base, p.sources)
    scan = Scan()
    for rel in files:
        scan_file(os.path.join(base, rel), rel, scan)
    declared = {d.name for d in scan.decls}
    if p.audit_lean:
        names, opens = audit_names_from_lean(os.path.join(base, p.audit_lean))
    else:
        names, opens = audit_names_from_build_yml(os.path.join(base, p.audit_build_yml)), []
    for extra in p.extra_audit:
        if os.path.exists(os.path.join(base, extra)):
            more, more_opens = audit_names_from_lean(os.path.join(base, extra))
            names = list(names) + list(more)
            opens = list(opens) + list(more_opens)
    audited, unresolved = set(), []
    for nm in names:
        r = resolve(nm, declared, opens)
        (audited.add(r) if r else unresolved.append(nm))
    inline = 0
    for rel in lean_files(base, p.inline_audit):
        nms, _ = audit_names_from_lean(os.path.join(base, rel))
        for nm in nms:
            if nm in declared and nm not in audited:
                audited.add(nm)
                inline += 1
    shown_only = []
    if p.shown_lean:
        sh, sh_opens = audit_names_from_lean(os.path.join(base, p.shown_lean))
        shown_only = [r for nm in sh if (r := resolve(nm, declared, sh_opens)) and r not in audited]
    readmes = [os.path.join(base, "README.md")] + ([os.path.join(base, p.readme)] if p.readme else [])
    idx = suffix_index(declared)
    first = {}
    for d in scan.decls:
        first.setdefault(d.name, d)
    # A README token names one theorem; if it is ambiguous (several declarations end with it), it is
    # satisfied when any of them is audited, and reported with the first candidate otherwise.
    headline, missing_head, seen = [], [], set()
    for t in sorted(headline_tokens(readmes)):
        cands = sorted(idx.get(t, ()), key=lambda n: (first[n].file, first[n].line))
        if not cands or any(c in seen for c in cands):
            continue
        seen.update(cands)
        headline.append(first[cands[0]])
        if not any(c in audited for c in cands):
            missing_head.append(first[cands[0]] if len(cands) == 1 else
                                Decl(" | ".join(cands), first[cands[0]].file, first[cands[0]].line))
    for d in scan.decls:
        if d.marked and d.name not in seen:
            seen.add(d.name)
            headline.append(d)
            if d.name not in audited:
                missing_head.append(d)
    missing_all, seen = [], set()
    for d in scan.decls:
        if d.name not in audited and d.name not in seen:
            seen.add(d.name)
            missing_all.append(d)
    return Result(p.key, len(files), len(declared), scan.private, len(names), len(audited), unresolved, inline,
                  missing_all, headline, missing_all if strict else missing_head, shown_only, scan.warnings,
                  strict)


def run(base: str, packages: list[Package], report: bool, all_missing: str | None,
        strict: tuple[str, ...] = ()) -> int:
    t0 = time.perf_counter()
    results = [check_package(base, p, p.key in strict) for p in packages]
    dt = time.perf_counter() - t0
    bad = False
    if report:
        print(f"{'package':<11} {'files':>5} {'theorems':>8} {'private':>7} {'audit lines':>11} "
              f"{'audited':>7} {'unaudited':>9} {'headline':>8} {'headline missing':>16}")
        for r in results:
            print(f"{r.pkg:<11} {r.files:>5} {r.theorems:>8} {r.private:>7} {r.audited_names:>11} "
                  f"{r.audited_declared:>7} {len(r.missing_all):>9} {len(r.headline):>8} "
                  f"{len(r.missing_headline):>16}")
        print(f"(scanned in {dt:.2f} s)")
        for r in results:
            if r.unresolved_audit:
                print(f"note: {r.pkg}: {len(r.unresolved_audit)} audit line(s) name no theorem/lemma declared in "
                      f"the package (defs, or theorems of a dependency): " + ", ".join(r.unresolved_audit))
            if r.inline_added:
                print(f"note: {r.pkg}: {r.inline_added} theorem(s) audited only by in-file `#print axioms` lines in "
                      f"{', '.join(next(q for q in packages if q.key == r.pkg).inline_audit)} (checked by the xi5 "
                      f"workflow: no sorryAx, at least 5 standard lines)")
            if r.shown_only:
                print(f"note: {r.pkg}: printed by {packages[0].shown_lean} in CI but not checked: "
                      + ", ".join(r.shown_only))
    for r in results:
        for w in r.warnings:
            print(f"warning: {w}")
        if all_missing == r.pkg:
            for d in r.missing_all:
                print(f"{d.name}\t{d.file}:{d.line}")
        if r.missing_headline:
            bad = True
            kind = "theorem(s) (strict)" if r.strict else "headline theorem(s)"
            print(f"AUDIT COVERAGE FAILED: {r.pkg}: {len(r.missing_headline)} {kind} without a "
                  f"`#print axioms` line in the package's audit:")
            for d in r.missing_headline:
                why = "strict" if r.strict else "-- AUDIT marker" if d.marked else "named in a README"
                print(f"  {d.name}    ({d.file}:{d.line}; {why})")
    if not bad:
        print("AUDIT COVERAGE OK: " + "; ".join(f"{r.pkg} {len(r.headline)} headline theorems audited"
                                                 for r in results))
    return 1 if bad else 0


# ---------------------------------------------------------------------------------------------
# Self-test on a tiny fixture

FIXTURE = {
    "README.md": "Headline: `Foo.big`, `Bar.Baz.deep` and `dup` (ambiguous); `notATheorem` and `Foo.aDef` are ignored.\n",
    "Pkg/README.md": "Also `side`.\n",
    "Pkg/A.lean": '''/- a block /- nested -/ comment: theorem fake : True := trivial -/
namespace Foo
/-- doc: theorem alsoFake -/
@[simp] theorem big : True := trivial
private theorem hidden : True := trivial
def aDef : Nat := 1
-- AUDIT
/-- marked -/
@[simp]
protected lemma marked (n : Nat) : n = n := rfl
theorem dup : True := trivial
theorem small : True := by
  have s := "theorem inString : True"
  trivial
section helpers
theorem inSection : True := trivial
end helpers
end Foo
namespace Bar.Baz
theorem deep : True := trivial
theorem dup : True := trivial
theorem _root_.side : True := trivial
end Bar.Baz
open Foo in theorem withOpen : True := trivial
''',
    "Pkg/Audit.lean": "import A\nopen Foo\n#print axioms Foo.big\n#print axioms marked\n"
                      "#print axioms Foo.aDef\n#print axioms Foo.dup\n",
}


def self_test() -> int:
    with tempfile.TemporaryDirectory() as d:
        for rel, txt in FIXTURE.items():
            os.makedirs(os.path.dirname(os.path.join(d, rel)) or d, exist_ok=True)
            with open(os.path.join(d, rel), "w", encoding="utf-8") as f:
                f.write(txt)
        p = Package("pkg", ["Pkg/A.lean"], "Pkg/README.md", audit_lean="Pkg/Audit.lean")
        r = check_package(d, p)
        declared = sorted({x.name for x in r.missing_all} | {"Foo.big", "Foo.marked", "Foo.dup"})
        expect_declared = sorted(["Foo.big", "Foo.marked", "Foo.dup", "Bar.Baz.dup", "Foo.small", "Foo.inSection", "Bar.Baz.deep",
                                  "side", "withOpen"])
        checks = [
            ("declared theorems", declared, expect_declared),
            ("private skipped", r.private, 1),
            ("audited (Foo.big, marked via open Foo, Foo.dup)", r.audited_declared, 3),
            ("unresolved audit lines", r.unresolved_audit, ["Foo.aDef"]),
            ("headline", sorted(x.name for x in r.headline),
             ["Bar.Baz.deep", "Foo.big", "Foo.dup", "Foo.marked", "side"]),
            ("missing headline", sorted(x.name for x in r.missing_headline), ["Bar.Baz.deep", "side"]),
            ("warnings", r.warnings, []),
        ]
        ok = True
        for what, got, want in checks:
            if got != want:
                ok = False
                print(f"self-test FAILED: {what}: got {got!r}, want {want!r}")
        rc = run(d, [p], report=False, all_missing=None)
        if rc != 1:
            ok = False
            print("self-test FAILED: run() should exit 1 on the fixture")
        with open(os.path.join(d, "Pkg/Audit.lean"), "a", encoding="utf-8") as f:
            f.write("#print axioms Bar.Baz.deep\n#print axioms side\n")
        if run(d, [p], report=False, all_missing=None) != 0:
            ok = False
            print("self-test FAILED: run() should exit 0 once the fixture's headlines are audited")
        rs = check_package(d, p, strict=True)
        if sorted(x.name for x in rs.missing_headline) != ["Bar.Baz.dup", "Foo.inSection", "Foo.small", "withOpen"]:
            ok = False
            print(f"self-test FAILED: strict missing = {[x.name for x in rs.missing_headline]}")
    print("self-test OK" if ok else "self-test FAILED")
    return 0 if ok else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--report", action="store_true", help="print counts per package")
    ap.add_argument("--all-missing", metavar="PKG", help="list every unaudited theorem of PKG")
    ap.add_argument("--strict", metavar="PKG", action="append", default=[],
                    help="require every theorem of PKG to be audited (repeatable; e.g. erdos7)")
    ap.add_argument("--self-test", action="store_true", help="run the self-test on a tiny fixture")
    ap.add_argument("--root", default=ROOT, help="repository root (default: this script's ../)")
    a = ap.parse_args()
    if a.self_test:
        return self_test()
    return run(a.root, PACKAGES, a.report, a.all_missing, tuple(a.strict))


if __name__ == "__main__":
    sys.exit(main())
