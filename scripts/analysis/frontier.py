# The frontier of the covering method: which listed classes (not squares of units, not proved by
# the tree) become provable after refining further? For each listed class c mod M and each
# factor Q, split c into its Q lifts mod Q·M and test every lift for a reason (divisor,
# congruence witness, Elsholtz–Tao family), exactly as gen_tree.py does. Lifts with no reason
# are split again by the next factors, up to DEPTH levels. Search guide only: nothing here is
# trusted, and a class reported covered would still need a certificate checked by Lean.
#   usage: frontier.py <Base.lean of a tree> <M> [Q1,Q2,...] [DEPTH]
import os, re, sys, json
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from big_pipeline import witnesses, family_tags, first_family, unit_sqrt

def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        while n % d == 0:
            if d not in out: out.append(d)
            n //= d
        d += 1
    if n > 1 and n not in out: out.append(n)
    return out

def has_reason(mod, vals, need=1):
    """For each class in vals (mod `mod`): True if gen_tree.py would find a reason. With `need`,
    only moduli divisible by it are searched (the others are known to fail for these classes)."""
    kind = np.full(len(vals), -1, dtype=np.int64)
    wa = np.zeros_like(kind); wb = np.zeros_like(kind); wx = np.zeros_like(kind)
    for q in [q for q in prime_factors(mod) if q > 7]:
        kind[(kind < 0) & (vals % q == 0)] = 3
    witnesses(mod, vals, kind, wa, wb, wx, need)
    ok = kind >= 0
    op = [i for i in range(len(vals)) if not ok[i]]
    if op:
        for j, tl in family_tags(mod, vals[op], need=need).items():
            if first_family(int(vals[op[j]]), tl, mod): ok[op[j]] = True
    return ok

if __name__ == "__main__":
    src = open(sys.argv[1]).read()
    listed = []
    for m in re.finditer(r"def \w+Listed\d* : List Nat := \[(.*?)\]", src, re.S):
        listed += [int(x) for x in m.group(1).replace("\n", " ").split(",") if x.strip()]
    M = int(sys.argv[2])
    QS = [int(q) for q in (sys.argv[3] if len(sys.argv) > 3 else "2,3,4,5,6,7,8,9,10,11,12,29,31").split(",")]
    DEPTH = int(sys.argv[4]) if len(sys.argv) > 4 else 2

    def refine(classes, mod, depth):
        """Batched: for each class mod `mod`, the first factor Q (and recursively the factors for its
        leftover lifts) that settles it within `depth` levels, or None."""
        res = {c: None for c in classes}
        todo = list(classes)
        for Q in QS:
            if not todo: break
            vals = np.array([c + mod * j for c in todo for j in range(Q)], dtype=np.int64)
            ok = has_reason(mod * Q, vals)
            left = {}
            for k, c in enumerate(todo):
                miss = [int(vals[k * Q + j]) for j in range(Q) if not ok[k * Q + j]]
                if not miss: res[c] = [Q]
                elif depth > 1 and len(miss) <= 2: left[c] = miss
            if left:
                sub = refine([v for m in left.values() for v in m], mod * Q, depth - 1)
                for c, miss in left.items():
                    if all(sub[v] for v in miss): res[c] = [Q, [sub[v] for v in miss]]
            todo = [c for c in todo if res[c] is None]
            print(f"  mod {mod}, Q={Q}: {len(classes) - len(todo)} of {len(classes)} settled", flush=True)
        return res

    res = refine(listed, M, DEPTH)
    n = sum(v is not None for v in res.values())
    print(f"M={M}: {n} of {len(listed)} listed classes covered within depth {DEPTH}, factors {QS}")
    first = {}
    for v in res.values():
        if v: first[v[0]] = first.get(v[0], 0) + 1
    print("first factor used:", dict(sorted(first.items())))
    print("resisting:", [c for c, v in res.items() if v is None][:40])
    json.dump({str(c): v for c, v in res.items()}, open(f"frontier_{M}.json", "w"))
