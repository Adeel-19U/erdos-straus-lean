# Generate a tree certificate (ErdosStraus/Tree.lean) for Mordell's six classes, refined one
# prime at a time from 840 up to M = 840·p1·…·pL, followed by a final split of some of the
# remaining non-square classes by an extra factor (SPLITS). Writes ErdosStraus/<DIR>/*.lean and
# ErdosStraus/<DIR>.lean with the theorem ES_<PFX> and the list <PFX>Listed of excluded classes.
# The classes left open at each level are exactly the counts of Salez's sieve.
#   usage: PRIMES=11,13,17,19 SPLITS=2,3,6,17,19 PFX=... DIR=... DOC="..." [ECH=600 EFILE=6000] gen_tree.py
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
EFILE = int(os.environ.get("EFILE", "6000"))   # entries per file (about)
NROOT = int(os.environ.get("NROOT", "16"))     # subtrees start at the first level with this many chunks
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
side = f"{PFX}Side"
base = hdr + ["public import ErdosStraus.Tree", "", "@[expose] public section", "",
              f"/-! Data for the tree certificate mod {M:,}. Generated by scripts/gen_tree.py. -/", "",
              f"/-- The listed classes mod {M:,}: neither squares of units nor proved by the tree. -/"] + lit(extra, f"{PFX}Listed") + \
       ["", f"/-- Field bases (A, B) of the packed entries (`unpack`). -/", f"def {PFX}Q : Nat × Nat := ({A}, {B})", "",
        "set_option maxRecDepth 100000 in",
        f"/-- The listed classes as a balanced search tree, for `entryOK` (`{PFX}ListedT_toList`). -/",
        f"noncomputable def {PFX}ListedT : NatTree :=\n  {natTree(extra)}", "",
        f"/-- The hypothesis of the final theorem, with the listed classes as a tree. -/",
        f"abbrev {side} (n : Nat) : Prop :=\n  n % {M} ∉ {PFX}ListedT.toList ∧ ∀ a, Nat.gcd a {M} = 1 → a * a % {M} ≠ n % {M}", ""]
open(os.path.join(OUT, DIR, "Base.lean"), "w").write("\n".join(base) + "\n")
listed = hdr + [f"public import ErdosStraus.{DIR}.Base", "", "@[expose] public section", "",
                f"theorem {PFX}ListedT_toList : {PFX}ListedT.toList = {PFX}Listed := by\n  decide +kernel"]
open(os.path.join(OUT, DIR, "Listed.lean"), "w").write("\n".join(listed) + "\n")

# The chunks form a tree: a chunk of level li is a run of parents of that level, and its open
# children (the parents of level li + 1 that it leaves open) are cut into the chunks of level
# li + 1 below it; after the last level they are the split chunks. A chunk's list of open
# children, xO, is defined as the concatenation of its children's parent lists, so the levels
# fit together by definition, and `x_open` checks that the children left open are exactly those.
L = len(levels)
lvP = [lv[2] for lv in levels] + [[c for c, _ in splits]]        # parents of each level
pre = []                                                          # open children before parent i
for li, (m, p, P, G, fin) in enumerate(levels):
    acc = [0]
    for g in G: acc.append(acc[-1] + sum(1 for e in g if e[0] == 15))
    pre.append(acc)
class Node:
    def __init__(s, li, a, b, name): s.li, s.a, s.b, s.name, s.kids = li, a, b, name, []
def cuts(a, b, size):           # pieces of the range [a, b) of at most `size` parents
    return [(i, min(i + size, b)) for i in range(a, b, size)]
def scuts(a, b):                # pieces of split parents of about ECH entries
    out, i = [], a
    while i < b:
        j, n = i, 0
        while j < b and (j == i or n + len(splits[j][1]) <= ECH):
            n += len(splits[j][1]); j += 1
        out.append((i, j)); i = j
    return out
cnts = [0] * (L + 1)
def mk(li, a, b):
    x = Node(li, a, b, f"{PFX}SC{cnts[li]}" if li == L else f"{PFX}L{li}C{cnts[li]}")
    cnts[li] += 1
    return x
roots0 = [mk(0, a, b) for a, b in cuts(0, len(lvP[0]), max(1, ECH // levels[0][1]))]
frontier = roots0
for li in range(L):
    nxt = []
    for x in frontier:
        oa, ob = pre[li][x.a], pre[li][x.b]
        pieces = scuts(oa, ob) if li + 1 == L else cuts(oa, ob, max(1, ECH // levels[li + 1][1]))
        x.kids = [mk(li + 1, a, b) for a, b in pieces]
        nxt += x.kids
    frontier = nxt
def nodes_at(x, li):            # the chunks of level li below x, in order
    return [x] if x.li == li else [y for c in x.kids for y in nodes_at(c, li)]
def size(x):                    # entries below x (for cutting files)
    n = (sum(len(g) for g in levels[x.li][3][x.a:x.b]) if x.li < L else
         sum(len(splits[i][1]) for i in range(x.a, x.b)))
    return n + sum(size(c) for c in x.kids)

def bal(xs, join, empty):     # a balanced binary combination, so proof terms stay shallow
    if not xs: return empty
    if len(xs) == 1: return xs[0]
    h = len(xs) // 2
    return join(bal(xs[:h], join, empty), bal(xs[h:], join, empty))
EMPTY = "([] : List Nat)"
def cat(xs): return bal(xs, lambda a, b: f"({a} ++ {b})", EMPTY)
def app(xs): return bal(xs, lambda a, b: f"(Covers.append {a} {b})", "Covers.nil")
def shape(x, li, leaf, empty):  # the chunks of level li below x, nested like the tree
    if x.li == li: return leaf(x)
    return bal([shape(c, li, leaf, empty) for c in x.kids], lambda a, b: f"({a} ++ {b})" if empty == EMPTY else f"(Covers.append {a} {b})", empty)
def shapeP(x, li): return shape(x, li, lambda y: f"{y.name}P", EMPTY)
def shapeO(x, li): return shape(x, li, lambda y: EMPTY if y.li == L else f"{y.name}O", EMPTY)
def sideOf(li): return side if li == L - 1 else "(fun _ => True)"
def leafCov(y):
    if y.li == L: return f"(splitOK_covers (by decide) {y.name}_ok)"
    hf = "(fun _ hs _ => hs)" if y.li == L - 1 else "(fun _ _ h => absurd h (by decide))"
    return f"(levelOK_covers_of (by decide) (by decide) {hf} {y.name}_ok {y.name}_open)"
def shapeCov(x, li): return shape(x, li, leafCov, "Covers.nil")
def mods(li): return (levels[li][0], levels[li][0] * levels[li][1]) if li < L else (M, M)

def chunkData(x):               # the definitions and checks of one chunk
    out = []
    if x.li < L:
        m, p, P, G, fin = levels[x.li]
        if fin:
            out.append(f"noncomputable def {x.name}S : List Nat := [\n  {wrap([raw(v) for v in S[x.a:x.b]])}]")
        out.append(f"noncomputable def {x.name}P : List Nat := [\n  {wrap([str(r) for r in P[x.a:x.b]])}]")
        out.append(f"noncomputable def {x.name}G : List (List Nat) := [\n  " +
                   ",\n  ".join("[" + ", ".join(raw(pack(e, r + m * j)) for j, e in enumerate(g)) + "]"
                                 for r, g in zip(P[x.a:x.b], G[x.a:x.b])) + "]")
        out.append(f"theorem {x.name}_ok : levelOK {m} {p} {PFX}ListedT {PFX}Q {'true' if fin else 'false'} "
                   f"{x.name}P {x.name + 'S' if fin else '[]'} {x.name}G = true := by\n  decide +kernel")
        out.append(f"noncomputable def {x.name}O : List Nat := {cat([f'{c.name}P' for c in x.kids])}")
        out.append(f"theorem {x.name}_open : opens {m} {x.name}P {x.name}G = {x.name}O := by\n  decide +kernel")
    else:
        g = splits[x.a:x.b]
        out.append(f"noncomputable def {x.name}P : List Nat := [\n  {wrap([str(c) for c, _ in g])}]")
        out.append(f"noncomputable def {x.name}G : List (List Nat) := [\n  " +
                   ",\n  ".join("[" + ", ".join(raw(pack(e, c + M * j)) for j, e in enumerate(gr)) + "]"
                                 for c, gr in g) + "]")
        out.append(f"theorem {x.name}_ok : splitOK {M} {PFX}Q {x.name}P {x.name}G = true := by\n  decide +kernel")
    return out + [""]
def post(x):                    # chunk data below and at x, children first
    return [l for c in x.kids for l in post(c)] + chunkData(x)

# The subtree files: the chunks of level FL (the first level with at least NROOT chunks) and
# everything below them, cut into files of about EFILE entries; each file proves, for each of its
# subtrees and each level, that the chunks of that level in the subtree cover their parents.
# The chunks above level FL are checked in the top file.
FL = next((li for li in range(L + 1) if cnts[li] >= NROOT), L)
roots = [y for x in roots0 for y in nodes_at(x, FL)]
groups, cur, n = [], [], 0
for x in roots:
    if cur and n + size(x) > EFILE: groups.append(cur); cur, n = [], 0
    cur.append(x); n += size(x)
if cur: groups.append(cur)
def depth(x): return x.li if not x.kids else max(depth(c) for c in x.kids)
for k, grp in enumerate(groups):
    body = hdr + [f"public import ErdosStraus.{DIR}.Base", "", "@[expose] public section", ""]
    for x in grp:
        body += post(x)
        for li in range(FL, depth(x) + 1):
            m, Mx = mods(li)
            body.append(f"theorem {x.name}_cov{li} : Covers {m} {Mx} {sideOf(li)}\n    {shapeP(x, li)}\n    {shapeO(x, li)} :=\n  {shapeCov(x, li)}")
        body.append("")
    open(os.path.join(OUT, DIR, f"L{k}.lean"), "w").write("\n".join(body) + "\n")

def topCov(x, li):              # level li below x: chunks above FL inline, subtrees by name
    if x.li == FL: return f"{x.name}_cov{li}" if depth(x) >= li else "Covers.nil"
    if x.li == li: return leafCov(x)
    return bal([topCov(c, li) for c in x.kids], lambda a, b: f"(Covers.append {a} {b})", "Covers.nil")
top = hdr + [f"public import ErdosStraus.{DIR}.L{k}" for k in range(len(groups))] + \
      [f"public import ErdosStraus.{DIR}.Listed", "public import ErdosStraus.IonascuWilson", "",
       "@[expose] public section", "", DOC, ""]
def postTop(x):
    if x.li >= FL: return []
    return [l for c in x.kids for l in postTop(c)] + chunkData(x)
for x in roots0: top += postTop(x)
for li in range(L + 2):
    top.append(f"noncomputable def {PFX}Open{li} : List Nat :=\n  " +
               (cat([shapeP(x, li) for x in roots0]) if li <= L else cat([shapeO(x, L) for x in roots0])))
top.append("")
for li in range(L + 1):
    m, Mx = mods(li)
    what = (f"Level {li + 1}: from classes mod {m:,} to classes mod {Mx:,}." if li < L else
            "The final split: every class left open at the last level has a solution.")
    top.append(f"/-- {what} -/")
    top.append(f"theorem {PFX}Cov{li} : Covers {m} {Mx} {sideOf(li)} {PFX}Open{li} {PFX}Open{li + 1} :=")
    top.append(f"  {bal([topCov(x, li) for x in roots0], lambda a, b: f'(Covers.append {a} {b})', 'Covers.nil')}")
    top.append("")
top += [f"/-- Every n ≥ 2 that is not the square of a unit mod {M} and not in `{PFX}Listed` has a solution. -/",
        f"theorem ES_{PFX} (n : Nat) (h2 : 2 ≤ n) (hsq : ∀ a, Nat.gcd a {M} = 1 → a * a % {M} ≠ n % {M})",
        f"    (h : n % {M} ∉ {PFX}Listed) : ES n := by",
        "  have hn : 0 < n := by omega",
        "  if he : n % 840 ∈ EXC then",
        f"    have o0 : n % 840 ∈ {PFX}Open0 := by simpa [{PFX}Open0, {PFX}L0C0P, EXC] using he"]
for li in range(L + 1):
    arg = f"⟨{PFX}ListedT_toList ▸ h, hsq⟩" if li == L - 1 else "trivial"
    top.append(f"    rcases {PFX}Cov{li} n hn {arg} o{li} with e | o{li + 1}")
    top.append("    · exact e")
top.append(f"    · simp [{PFX}Open{L + 1}] at o{L + 1}")
top.append("  else exact mordell n h2 he")
open(os.path.join(OUT, DIR + ".lean"), "w").write("\n".join(top) + "\n")
print(f"M={M}: A=2^{A.bit_length() - 1}, B=2^{B.bit_length() - 1}, {sum(cnts)} chunks ({len(roots)} subtrees from level {FL}) in {len(groups)} files, listed {len(extra)}, split {len(splits)}")
