# Generate a tree certificate (ErdosStraus/Tree.lean) for Mordell's six classes, refined one
# prime at a time from 840 up to M = 840·p1·…·pL, followed by a final split of some of the
# remaining non-square classes by an extra factor (SPLITS). Writes ErdosStraus/<DIR>/*.lean and
# ErdosStraus/<DIR>.lean with the theorem ES_<PFX> and the list <PFX>Listed of excluded classes.
# The classes left open at each level are exactly the counts of Salez's sieve.
#   usage: PRIMES=11,13,17,19 SPLITS=2,3,6,17,19 PFX=... DIR=... DOC="..." gen_tree.py
import os, sys
import numpy as np
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from big_pipeline import witnesses, family_tags, first_family, unit_sqrt
from math import gcd

EXC = [1, 121, 169, 289, 361, 529]
PRIMES = [int(x) for x in os.environ["PRIMES"].split(",")]
SPLITS = [int(x) for x in os.environ.get("SPLITS", "").split(",") if x]
PFX = os.environ["PFX"]; DIR = os.environ["DIR"]; DOC = os.environ.get("DOC", "")
ECH = int(os.environ.get("ECH", "600"))        # entries per chunk theorem
PER = int(os.environ.get("PER", "8"))          # chunk theorems per file
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "ErdosStraus")
K = {"I1": 5, "I2": 6, "I3": 7, "I4": 8, "II2": 9, "II3": 10}

def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        while n % d == 0:
            if d not in out: out.append(d)
            n //= d
        d += 1
    if n > 1 and n not in out: out.append(n)
    return out

def reasons(mod, vals):
    """A reason for each class in vals (mod `mod`), or None: divisor, witness, family."""
    kind = np.full(len(vals), -1, dtype=np.int64)
    wa = np.zeros_like(kind); wb = np.zeros_like(kind); wx = np.zeros_like(kind)
    for q in [q for q in prime_factors(mod) if q > 7]:
        sel = (kind < 0) & (vals % q == 0); kind[sel] = 3; wa[sel] = q
    witnesses(mod, vals, kind, wa, wb, wx)
    ent = [(int(kind[i]), int(wa[i]), int(wb[i]), int(wx[i])) if kind[i] >= 0 else None
           for i in range(len(vals))]
    op = [i for i in range(len(vals)) if ent[i] is None]
    if op:
        for j, tl in family_tags(mod, vals[op]).items():
            f = first_family(int(vals[op[j]]), tl, mod)
            if f: ent[op[j]] = (K[f["family"][0]], *f["family"][1:])
    return ent

# The levels of the sieve.
import pickle
CACHE = os.environ.get("CACHE")   # optional: reuse the search results of an identical earlier run
if CACHE and os.path.exists(CACHE):
    levels, extra, split_of, M, parents = pickle.load(open(CACHE, "rb"))
else:
    levels = []                     # (m, p, parents, groups, final)
    parents = list(EXC); m = 840; extra = []; split_of = {}
    for li, p in enumerate(PRIMES):
        fin = li == len(PRIMES) - 1
        mp = m * p
        kids = np.array([r + m * j for r in parents for j in range(p)], dtype=np.int64)
        ent = reasons(mp, kids)
        nxt = []
        if fin:
            listed = [int(kids[i]) for i in range(len(kids)) if ent[i] is None and unit_sqrt(int(kids[i]), mp) is None]
            todo = list(listed)
            for Q in SPLITS:        # last step: split listed classes by an extra factor
                if not todo: break
                vals = np.array([c + mp * j for c in todo for j in range(Q)], dtype=np.int64)
                e2 = reasons(mp * Q, vals)
                keep = []
                for k, c in enumerate(todo):
                    g = e2[k * Q:(k + 1) * Q]
                    if all(x is not None for x in g): split_of[c] = g
                    else: keep.append(c)
                todo = keep
                print(f"  split by {Q}: {len(listed) - len(todo)} of {len(listed)} listed classes covered so far", flush=True)
        for i in range(len(kids)):
            if ent[i] is None:
                c = int(kids[i])
                if not fin:
                    ent[i] = (15, 0, 0, 0); nxt.append(c)
                elif c in split_of:
                    ent[i] = (15, 0, 0, 0); nxt.append(c)
                else:
                    s = unit_sqrt(c, mp)
                    if s is not None: ent[i] = (0, s, 0, 0)
                    else: ent[i] = (0, 0, 0, 0); extra.append(c)
        levels.append((m, p, parents, [ent[k * p:(k + 1) * p] for k in range(len(parents))], fin))
        print(f"level {mp}: {len(kids)} classes, open {len(nxt)}" + (f" (split), listed {len(extra)}" if fin else ""), flush=True)
        parents = nxt; m = mp
    M = m
    if CACHE: pickle.dump((levels, extra, split_of, M, parents), open(CACHE, "wb"))
splits = [(c, split_of[c]) for c in parents]          # the final split, in tree order

# Square roots at the last level: each parent r mod m gets one root s (list S), and a square
# child c = r + m·j stores t + 1 for its root s + m·t (by CRT such a t < p exists).
fm, fp, fP, fG, _ = levels[-1]
S = []
for r, g in zip(fP, fG):
    sq = [j for j, e in enumerate(g) if e[0] == 0 and e[1] > 0]
    s0 = unit_sqrt(r, fm) if sq else 0
    S.append(s0 or 0)
    for j in sq:
        c = r + fm * j
        t = next(t for t in range(fp) if (s0 + fm * t) ** 2 % (fm * fp) == c and gcd(s0 + fm * t, fm * fp) == 1)
        g[j] = (0, t + 1, 0, 0)
allent = [e for lv in levels for g in lv[3] for e in g] + [e for _, g in splits for e in g]
# Packing: a square-root entry (kind 0) is stored as 16·(t + 1); any other entry as kind + 16·(a + A·(b + B·x)),
# with A and B just large enough for the parameters a and b that occur.
A = 1 << max(1, max(e[1].bit_length() for e in allent if e[0] != 0))
B = 1 << max(1, max(e[2].bit_length() for e in allent if e[0] != 0))
assert all(e[2] == e[3] == 0 for e in allent if e[0] == 0)
def pack(e, c):                 # the entry e for the class c (see `unpack`)
    k, a, b, x = e
    if k == 0: return 16 * a
    assert a < A and b < B
    if k == 2:                  # Type II: store t for e = 4ab - (c mod 4ab) + 4ab·t
        m4 = 4 * a * b
        x, rem = divmod(x - (m4 - c % m4), m4)
        assert rem == 0 and x >= 0
    return k + 16 * (a + A * (b + B * x))

def wrap(items, per=12): return ",\n  ".join(", ".join(items[i:i + per]) for i in range(0, len(items), per))
# The data are `noncomputable def`s: only the kernel evaluates them (`decide +kernel`), and
# compiling large literals would cost more than checking them. The bulk entry lists use raw
# literals (`nat_lit`), which the kernel reads directly.
def raw(x): return f"nat_lit {x}"
def lit(xs, name):              # a list literal, built from pieces when long
    if len(xs) <= 1000: return [f"noncomputable def {name} : List Nat := [\n  {wrap([str(r) for r in xs])}]"]
    out = [f"noncomputable def {name}{k} : List Nat := [\n  {wrap([str(r) for r in xs[i:i + 1000]])}]"
           for k, i in enumerate(range(0, len(xs), 1000))]
    return out + [f"noncomputable def {name} : List Nat := " + " ++ ".join(f"{name}{k}" for k in range(len(out)))]
def natTree(xs):              # a balanced search tree whose in-order list is xs (sorted)
    if not xs: return ".leaf"
    h = len(xs) // 2
    return f"(.node {natTree(xs[:h])} {xs[h]} {natTree(xs[h + 1:])})"
hdr = ["module", ""]
os.makedirs(os.path.join(OUT, DIR), exist_ok=True)
for f in os.listdir(os.path.join(OUT, DIR)): os.remove(os.path.join(OUT, DIR, f))
extra.sort()
base = hdr + ["public import ErdosStraus.Tree", "", "@[expose] public section", "",
              f"/-! Data for the tree certificate mod {M:,}. Generated by scripts/gen_tree.py. -/", "",
              f"/-- The listed classes mod {M:,}: neither squares of units nor proved by the tree. -/"] + lit(extra, f"{PFX}Listed") + \
       ["", f"/-- Field bases (A, B) of the packed entries (`unpack`). -/", f"def {PFX}Q : Nat × Nat := ({A}, {B})", "",
        "set_option maxRecDepth 100000 in",
        f"/-- The listed classes as a balanced search tree, for `entryOK`. -/",
        f"noncomputable def {PFX}ListedT : NatTree :=\n  {natTree(extra)}", "",
        f"theorem {PFX}ListedT_toList : {PFX}ListedT.toList = {PFX}Listed := by\n  decide +kernel", ""]
open(os.path.join(OUT, DIR, "Base.lean"), "w").write("\n".join(base) + "\n")

files, cur, nfile, cnt = [], [], 0, 0
def flush():
    global cur, nfile
    if not cur: return
    body = hdr + [f"public import ErdosStraus.{DIR}.Base", "", "@[expose] public section", ""] + cur
    open(os.path.join(OUT, DIR, f"L{nfile}.lean"), "w").write("\n".join(body) + "\n")
    files.append(nfile); nfile += 1; cur = []
def chunk(nm, P, G, stmt, m, level=True):
    global cnt
    cur.append(f"noncomputable def {nm}P : List Nat := [\n  {wrap([str(r) for r in P])}]")
    cur.append(f"noncomputable def {nm}G : List (List Nat) := [\n  " +
               ",\n  ".join("[" + ", ".join(raw(pack(e, r + m * j)) for j, e in enumerate(g)) + "]"
                             for r, g in zip(P, G)) + "]")
    cur.append(f"theorem {nm}_ok : {stmt} = true := by\n  decide +kernel")
    if level:           # the open children, so the top file never recomputes them
        O = [r + m * j for r, g in zip(P, G) for j, e in enumerate(g) if e[0] == 15]
        cur.append(f"noncomputable def {nm}O : List Nat := [\n  {wrap([raw(r) for r in O])}]" if O else f"def {nm}O : List Nat := []")
        cur.append(f"theorem {nm}_open : opens {m} {nm}P {nm}G = {nm}O := by\n  decide +kernel")
    cur.append("")
    cnt += 1
    if cnt % PER == 0: flush()
chunkids = []
for li, (m, p, P, G, fin) in enumerate(levels):
    per = max(1, ECH // p); ids = []
    for c0 in range(0, len(P), per):
        i = len(ids); ids.append(i); nm = f"{PFX}L{li}C{i}"
        if fin:
            cur.append(f"noncomputable def {nm}S : List Nat := [\n  {wrap([raw(x) for x in S[c0:c0 + per]])}]")
        chunk(nm, P[c0:c0 + per], G[c0:c0 + per],
              f"levelOK {m} {p} {PFX}ListedT {PFX}Q {'true' if fin else 'false'} {nm}P {nm + 'S' if fin else '[]'} {nm}G", m)
    chunkids.append(ids)
sids = []
if splits:
    c0 = 0
    while c0 < len(splits):     # chunks of about ECH entries
        size, c1 = 0, c0
        while c1 < len(splits) and (c1 == c0 or size + len(splits[c1][1]) <= ECH):
            size += len(splits[c1][1]); c1 += 1
        i = len(sids); sids.append(i); nm = f"{PFX}SC{i}"
        chunk(nm, [c for c, _ in splits[c0:c1]], [g for _, g in splits[c0:c1]], f"splitOK {M} {PFX}Q {nm}P {nm}G", M, level=False)
        c0 = c1
flush()

def bal(xs, join, empty):     # a balanced binary combination, so proof terms stay shallow
    if not xs: return empty
    if len(xs) == 1: return xs[0]
    h = len(xs) // 2
    return join(bal(xs[:h], join, empty), bal(xs[h:], join, empty))
def cat(xs): return bal(xs, lambda a, b: f"({a} ++ {b})", "([] : List Nat)")
def app(xs): return bal(xs, lambda a, b: f"(Covers.append {a} {b})", None)
L = len(levels)
side = f"(fun n => n % {M} ∉ {PFX}Listed ∧ ∀ a, Nat.gcd a {M} = 1 → a * a % {M} ≠ n % {M})"
top = hdr + [f"public import ErdosStraus.{DIR}.L{k}" for k in files] + ["public import ErdosStraus.IonascuWilson", "",
             "@[expose] public section", "", DOC, ""]
for li in range(L):
    top.append(f"noncomputable def {PFX}Open{li} : List Nat := {cat([f'{PFX}L{li}C{i}P' for i in chunkids[li]])}")
top.append(f"noncomputable def {PFX}Open{L} : List Nat := {cat([f'{PFX}SC{i}P' for i in sids])}")
top.append("")
for li, (m, p, P, G, fin) in enumerate(levels):
    ids = chunkids[li]
    sd = side if fin else "(fun _ => True)"
    hf = f"(fun _ hs _ => {PFX}ListedT_toList ▸ hs)" if fin else "(fun _ _ h => absurd h (by decide))"
    top.append(f"theorem {PFX}Link{li} :\n    {cat([f'{PFX}L{li}C{i}O' for i in ids])} =\n    {PFX}Open{li + 1} := by\n  decide +kernel")
    top.append(f"/-- Level {li + 1}: from classes mod {m:,} to classes mod {m * p:,}. -/")
    top.append(f"theorem {PFX}Cov{li} : Covers {m} {m * p} {sd} {PFX}Open{li} {PFX}Open{li + 1} := by")
    top.append(f"  rw [← {PFX}Link{li}]")
    top.append(f"  exact {app([f'(levelOK_covers_of (by decide) (by decide) {hf} {PFX}L{li}C{i}_ok {PFX}L{li}C{i}_open)' for i in ids])}")
    top.append("")
top.append(f"/-- The final split: every class left open at the last level has a solution. -/")
if sids:
    top.append(f"theorem {PFX}Cov{L} : Covers {M} {M} (fun _ => True) {PFX}Open{L} [] :=")
    top.append(f"  {app([f'(splitOK_covers (by decide) {PFX}SC{i}_ok)' for i in sids])}")
else:
    top.append(f"theorem {PFX}Cov{L} : Covers {M} {M} (fun _ => True) {PFX}Open{L} [] := by")
    top.append(f"  intro n _ _ h; simp [{PFX}Open{L}] at h")
top.append("")
top += [f"/-- Every n ≥ 2 that is not the square of a unit mod {M} and not in `{PFX}Listed` has a solution. -/",
        f"theorem ES_{PFX} (n : Nat) (h2 : 2 ≤ n) (hsq : ∀ a, Nat.gcd a {M} = 1 → a * a % {M} ≠ n % {M})",
        f"    (h : n % {M} ∉ {PFX}Listed) : ES n := by",
        "  have hn : 0 < n := by omega",
        "  if he : n % 840 ∈ EXC then",
        f"    have o0 : n % 840 ∈ {PFX}Open0 := by simpa [{PFX}Open0, {PFX}L0C0P, EXC] using he"]
for li in range(L + 1):
    arg = "⟨h, hsq⟩" if li == L - 1 else "trivial"
    top.append(f"    rcases {PFX}Cov{li} n hn {arg} o{li} with e | o{li + 1}")
    top.append("    · exact e")
top.append(f"    · exact absurd o{L + 1} (by simp)")
top.append("  else exact mordell n h2 he")
open(os.path.join(OUT, DIR + ".lean"), "w").write("\n".join(top) + "\n")
print(f"M={M}: A=2^{A.bit_length() - 1}, B=2^{B.bit_length() - 1}, {cnt} chunk theorems in {len(files)} files, listed {len(extra)}, split {len(splits)}")
