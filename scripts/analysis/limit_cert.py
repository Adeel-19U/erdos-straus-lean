# Brief 13, §5 of notes/limit-set.md: an explicit certificate for the "easy direction" at p = 17 and q.
# For every pair (u mod 17 a non-residue, v mod q a unit) other than the survivors (u in {5, 7}, v = 1),
# find a family class of level <= (1, 1) containing the point (u at 17, v at q, 1 elsewhere) and verify
# it exactly (profinite.verify: the Section 10 polynomials satisfy 4xyz = n(xy + yz + zx) identically).
# Prints the classes and N'' = lcm of the S-free parts of their moduli.
# usage: python3 limit_cert.py q [B]  |  python3 limit_cert.py single p     (needs profinite.py from branch research-notes on the path)
import sys
from math import gcd
from profinite import Point, hits, verify

def main(q, B=3000):
    p = 17
    nonres = [u for u in range(1, p) if pow(u, (p - 1) // 2, p) == p - 1]
    N2, rows, missing = 1, [], []
    for u in nonres:
        for v in range(1, q):
            if u in (5, 7) and v == 1:
                continue
            pt = Point({p: u, q: v}, T=1, prec={p: 1, q: 1})
            ok = [x for x in hits(pt, B) if verify(*x)]
            if not ok:   # retry with a larger small-pair bound (first hit only)
                ok = [x for x in hits(pt, 20 * B, first=True) if verify(*x)]
            if not ok:
                missing.append((u, v)); continue
            ok.sort(key=lambda x: x[2])
            fam, par, m, r = ok[0]
            mm = m
            for l in (p, q):
                while mm % l == 0: mm //= l
            assert r % mm == 1 % mm and (m % p or r % p == u) and (m % q or r % q == v)
            N2 = N2 * mm // gcd(N2, mm)
            rows.append((u, v, fam, par, m, r))
    for row in rows:
        u, v, fam, par, m, r = row
        print("u=%2d v=%2d  %-3s %-18s class %d mod %d" % (u, v, fam, par, r, m))
    print("pairs certified:", len(rows), " missing:", missing)
    f = {}
    n = N2
    for l in range(2, 10 ** 6):
        while n % l == 0: f[l] = f.get(l, 0) + 1; n //= l
        if n == 1: break
    print("N'' =", N2, "=", " * ".join(f"{l}^{e}" if e > 1 else str(l) for l, e in sorted(f.items())))

def single(p, B=3000):
    """Every xi(u), u a non-residue mod p, in an explicit verified family class with p || m (p = 11, 13)."""
    for u in range(1, p):
        if pow(u, (p - 1) // 2, p) != p - 1: continue
        pt = Point({p: u}, T=1, prec={p: 1})
        ok = sorted([x for x in hits(pt, B) if verify(*x)], key=lambda x: x[2])
        print(f"p={p} u={u}: " + ("%s %s class %d mod %d" % (ok[0][0], ok[0][1], ok[0][3], ok[0][2]) if ok else "NONE FOUND"))

if __name__ == "__main__":
    if sys.argv[1] == "single": single(int(sys.argv[2]))
    else: main(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 3000)
