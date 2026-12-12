# An exact, faster equivalent of frontier.has_reason for large moduli and many classes.
#
# frontier.has_reason runs one numpy pass over all classes for every candidate (witness or
# Elsholtz–Tao family tag), in Python integers above 2·10^9. Every one of those tests is a
# congruence on the class L: either  u·L + v ≡ 0 (mod n), which is solved exactly once per tag
# (Python integers) into  L ≡ t (mod n'), or, for the I2/I3 tags, such a base congruence plus a
# second condition checked exactly on the few classes that pass it. Here the solved tests of one
# modulus m are grouped by n', so each class is reduced once per n' and looked up in a sorted
# array of targets. Tags are enumerated in the same order as big_pipeline.family_tags, so the
# per-class candidate lists (capped at CAP) and hence the results are the same; compare.py-style
# agreement with frontier.has_reason is checked by  fastreason.py --check  (see notes).
# Search guide only: nothing here is trusted.
import os, sys
from functools import lru_cache
from math import gcd
import numpy as np
from sympy import factorint as _factorint
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
from big_pipeline import first_family, CAP   # noqa: E402  (the same exact identity builder)

@lru_cache(maxsize=1 << 18)   # bounded: long runs otherwise fill 8 GB
def factorint(n): return tuple(sorted(_factorint(n).items()))

def divs_f(fac):
    ds = [1]
    for p, k in fac:
        ds = [d * p ** i for d in ds for i in range(k + 1)]
    return sorted(ds)

@lru_cache(maxsize=1 << 18)
def sdiv(n): return tuple(divs_f(factorint(n)))

def lin(u, v, n):
    """u·L + v ≡ 0 (mod n)  <=>  L ≡ t (mod n'); returns (n', t) or None (no solution)."""
    u %= n; v %= n
    g = gcd(u, n)
    if v % g: return None
    n2 = n // g
    if n2 == 1: return (1, 0)
    return (n2, (-(v // g)) * pow(u // g, -1, n2) % n2)

class Tests:
    """Solved tests of one modulus: groups n' -> list of (t, id). Ids are enumeration order."""
    def __init__(self): self.g = {}; self.n = 0
    def add(self, sol, payload=None):
        i = self.n; self.n += 1
        if sol is not None: self.g.setdefault(sol[0], []).append((sol[1], i, payload))
        return i
    def hits(self, vals):
        """For each group: indices of vals (an int64 array) meeting a test -> list of (id, payload)."""
        out = {}
        for n2, lst in self.g.items():
            tg = np.array(sorted({t for t, _, _ in lst}), dtype=np.int64)
            X = vals % n2
            pos = np.searchsorted(tg, X)
            pos[pos == len(tg)] = 0
            hit = np.nonzero(tg[pos] == X)[0]
            if not len(hit): continue
            by = {}
            for t, i, pl in lst: by.setdefault(t, []).append((i, pl))
            for j in hit.tolist():
                out.setdefault(j, []).extend(by[int(X[j])])
        return out

def mod_divisors(fac_mod, need):
    return [m for m in divs_f(fac_mod) if m % need == 0]

def witness_ok(mod, vals, need, fac_mod):
    """Boolean array: a Type I/II congruence witness (big_pipeline.witnesses) exists."""
    ok = np.zeros(len(vals), dtype=bool)
    for m in mod_divisors(fac_mod, need):
        if m % 4: continue
        idx = np.nonzero(~ok)[0]
        if not len(idx): break
        q = m // 4; T = Tests()
        for a in sdiv(q):
            for b in sdiv(q // a):
                if b < a: continue
                c = q // (a * b)
                if c == 1:
                    for e in sdiv(a + b): T.add(lin(1, e, m))
                T.add(lin(a + b, c, m))
        for j in T.hits(vals[idx]): ok[idx[j]] = True
    return ok

def family_tags(mod, vals, need, fac_mod, cap=CAP):
    """Same lists (same order, same cap) as big_pipeline.family_tags(mod, vals, need=need)."""
    tags = {}
    for m in mod_divisors(fac_mod, need):
        T = Tests(); base = []          # base: (id, f, g, list of (a, c)) for I2/I3
        if m % 4 == 0:
            qq = m // 4
            for a in sdiv(qq):
                d = qq // a
                for f in sdiv(4 * a * a * d + 1): T.add(lin(1, f, m), ("I1", a, d, f))
                b = d
                for e in sdiv(a + b):
                    if gcd(e, 4 * a * b) == 1: T.add(lin(e, 1, m), ("I4", a, b, e))
            for a in sdiv(qq):
                for d in sdiv(qq // a):
                    e = qq // (a * d)
                    if gcd(4 * a * d, e) == 1: T.add(lin(1, 4 * a * a * d + e, m), ("II3", a, d, e))
            for f in sdiv(qq):
                g = qq // f
                if f == 1 or gcd(4 * g, f) != 1: continue
                ac = [(a, g // a) for a in sdiv(g)]
                i0 = T.n; T.n += 2 * len(ac)      # ids of I2/I3 tags, in family_tags' order
                T.g.setdefault(4 * g, []).append(((-f) % (4 * g), i0, ("BASE", f, ac)))
        f = m
        for t in [x for x in sdiv(f + 1) if x % 4 == 0]:
            ad = t // 4
            for a in sdiv(ad): T.add(lin(1, 4 * a * a * (ad // a), f), ("II2", a, ad // a, f))
        for j, hl in T.hits(vals).items():
            L = int(vals[j]) % m
            found = []
            for i, pl in hl:
                if pl[0] != "BASE": found.append((i, pl)); continue
                _, f, ac = pl
                for k, (a, c) in enumerate(ac):
                    if (L * a + c) % f == 0: found.append((i + 2 * k, ("I2", a, c, f)))
                    if (L * L + 4 * a * a * c) % f == 0: found.append((i + 2 * k + 1, ("I3", a, c, f)))
            if not found: continue
            found.sort(key=lambda x: x[0])
            lst = tags.setdefault(j, [])
            for _, tg in found:
                if len(lst) < cap: lst.append(tg)
    return tags

def has_reason(mod, vals, need=1, cap=CAP):
    """Same as frontier.has_reason(mod, vals, need). vals: int64 array of classes mod `mod`."""
    vals = np.asarray(vals, dtype=np.int64)
    fac_mod = factorint(mod)
    ok = np.zeros(len(vals), dtype=bool)
    for p, _ in fac_mod:
        if p > 7: ok |= (vals % p == 0)
    idx = np.nonzero(~ok)[0]
    w = witness_ok(mod, vals[idx], need, fac_mod)
    ok[idx[w]] = True
    op = np.nonzero(~ok)[0]
    if len(op):
        for j, tl in family_tags(mod, vals[op], need, fac_mod, cap).items():
            if first_family(int(vals[op[j]]), tl, mod): ok[op[j]] = True
    return ok

if __name__ == "__main__" and "--check" in sys.argv:
    # Compare with frontier.has_reason on random classes mod given moduli:  --check mod need n
    from frontier import has_reason as slow
    a = [x for x in sys.argv[1:] if x != "--check"]
    mod, need, n = int(a[0]), int(a[1]), int(a[2])
    rng = np.random.default_rng(1)
    vals = np.array(sorted(set(int(x) for x in rng.integers(1, mod, n))), dtype=np.int64)
    v2 = vals.astype(object) if mod > 2**62 else vals
    s = slow(mod, v2, need=need); f = has_reason(mod, vals, need)
    print(f"mod {mod} need {need}: {len(vals)} classes, slow ok {int(s.sum())}, fast ok {int(f.sum())}, "
          f"disagree {int((s != f).sum())}")
