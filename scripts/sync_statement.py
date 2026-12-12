# Copy the list <PFX>Listed of excluded non-square classes mod M (written by gen_tree.py into
# ErdosStraus/<DIR>/Base.lean) into the statements of Challenge.lean and Solution.lean
# (ErdosStraus.lean refers to it by name). The statements must name exactly the list the proof uses; Lean checks that.
#   usage: M=2762760 PFX=big DIR=Big SQ=1980 sync_statement.py
import re, os
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
M = int(os.environ["M"]); PFX = os.environ["PFX"]; DIR = os.environ["DIR"]
SQ = int(os.environ["SQ"])            # number of square-of-unit classes, for the text
src = open(os.path.join(ROOT, f"ErdosStraus/{DIR}/Base.lean")).read()
extra = []
for m in re.finditer(rf"def {PFX}Listed\d* : List Nat := \[(.*?)\]", src, re.S):
    extra += [int(x) for x in m.group(1).replace("\n", " ").split(",") if x.strip()]
def wrap(xs, per=10, ind="      "):
    return (",\n" + ind).join(", ".join(map(str, xs[i:i + per])) for i in range(0, len(xs), per))
new_list = "[" + wrap(extra) + "]"
for name in ["Challenge.lean", "Solution.lean"]:   # ErdosStraus.lean refers to the list by name
    p = os.path.join(ROOT, name); s = open(p).read()
    s, k = re.subn(rf"(\(h : n % {M} ∉\n      )\[.*?\]\)", lambda m: m.group(1) + new_list + ")", s, flags=re.S)
    assert k == 1, (name, k)
    if M == 2762760:
        s = re.sub(r"\b\d{2,3} listed classes( has a solution|\.)", lambda m: f"{len(extra)} listed classes" + m.group(1), s)
        s = re.sub(r"the \d{2,3} listed ones", f"the {len(extra)} listed ones", s)
        s = re.sub(r"excludes 2,\d{3} classes", f"excludes {SQ + len(extra):,} classes", s)
    open(p, "w").write(s)
print(f"mod {M}: {len(extra)} listed; {SQ + len(extra)} excluded in all")
