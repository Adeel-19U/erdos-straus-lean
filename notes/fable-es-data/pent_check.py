#!/usr/bin/env python3
"""pent_check.py -- exhaustive check of the pentagon (frieze) statements of notes/fable-es.md, sections 1.1-1.4.

For every n = 1 (mod 4), 5 <= n < LIMIT (primes, composites and squares alike) the set
    T_n = {(x, y, z) in N^3 : x*y*z = n + x + y}
is enumerated by brute force, and for every point the 5-tuple F = (y, x, u, z, v), u = x*z - 1, v = y*z - 1 is checked:

 (P1) the five exchange relations  y*u = x + n,  x*z = u + 1,  u*v = n*z + 1,  z*y = v + 1,  v*x = y + n;
 (P2) exactly two entries are even, they are not cyclically adjacent, and the entry between them (F_mid) is = 3 (mod 4);
 (P3) F mod 4 is one of 20 tuples: the 5 rotations of (1,2,3,2,1) ("classical") or one of 15 tuples containing a 0;
 (P4) [some entry = 0 mod 4]  <=>  8 | (n + x + y)(n z + 1);  and, when z is even:  <=>  Jacobi(u / n) = -1;
 (P5) every entry divisible by m gives an explicit decomposition m/n = 1/X + 1/Y + 1/Z (checked exactly for m = 2..9);
 (P6) odd squares: no point of T_{s^2} has an entry = 0 mod 4 (for every odd s, not only gcd(s, 210) = 1);
 (P7) for 3 !| n every point has an entry divisible by 3 (pigeonhole in P^1(F_3)).

Usage: python3 pent_check.py [LIMIT=3000]
"""
import sys
from fractions import Fraction
from math import gcd, isqrt

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 3000


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0


def T(n):
    pts = []
    # z >= 1 gives (x-1)(y-1) <= n+1; and y | n + x gives y <= n + x  (needed when x = 1)
    x = 1
    while (x - 1) * (x - 1) <= n + 1:
        y = x
        while (x - 1) * (y - 1) <= n + 1 and y <= n + x:
            if (n + x + y) % (x * y) == 0:
                z = (n + x + y) // (x * y)
                pts.append((x, y, z))
                if x != y:
                    pts.append((y, x, z))
            y += 1
        x += 1
    return pts


CLASSICAL = {(1, 2, 3, 2, 1), (2, 3, 2, 1, 1), (3, 2, 1, 1, 2), (2, 1, 1, 2, 3), (1, 1, 2, 3, 2)}


def decomp(n, F, m):
    """all decompositions m/n = 1/X + 1/Y + 1/Z read off from entries of F divisible by m"""
    y, x, u, z, v = F
    out = []
    if z % m == 0:
        d = z // m
        out.append((d * x * y, n * d * y, n * d * x))
    if x % m == 0:
        d = x // m
        out.append((d * v, z * n * d, z * n * d * v))
    if y % m == 0:
        d = y // m
        out.append((d * u, z * n * d, z * n * d * u))
    if u % m == 0:
        d = u // m
        out.append((d * y, v * n * d, v * d * y))
    if v % m == 0:
        d = v // m
        out.append((d * x, u * n * d, u * d * x))
    return out


stats = dict(n=0, points=0, good=0, classes=set(), bad_classes=set(), squares=0, sq_points=0, dec=0,
             jac_checked=0, primes=0, primes_no_good=[], nonsq_no_good=[])
viol = []
for n in range(5, LIMIT, 4):
    pts = T(n)
    is_sq = isqrt(n) ** 2 == n
    is_prime = n > 1 and all(n % q for q in range(2, isqrt(n) + 1))
    stats['n'] += 1
    anygood = False
    for (x, y, z) in pts:
        u, v = x * z - 1, y * z - 1
        F = (y, x, u, z, v)
        stats['points'] += 1
        # P1
        if not (y * u == x + n and x * z == u + 1 and u * v == n * z + 1 and z * y == v + 1 and v * x == y + n):
            viol.append(('P1', n, F))
        # P2
        ev = [i for i in range(5) if F[i] % 2 == 0]
        if len(ev) != 2 or (ev[1] - ev[0]) % 5 not in (2, 3):
            viol.append(('P2', n, F))
            continue
        i, j = ev
        mid = (i + 1) % 5 if (j - i) % 5 == 2 else (j + 1) % 5
        Fmid = F[mid]
        if Fmid % 4 != 3:
            viol.append(('P2mid', n, F))
        # P3
        cls = tuple(f % 4 for f in F)
        stats['classes'].add(cls)
        has0 = 0 in cls
        if not has0:
            stats['bad_classes'].add(cls)
            if cls not in CLASSICAL:
                viol.append(('P3', n, F))
        # P4
        c8 = ((n + x + y) * (n * z + 1)) % 8 == 0
        if has0 != c8:
            viol.append(('P4a', n, F))
        if z % 2 == 0:                      # then gcd(u, n) = 1 because u*v = n*z + 1
            stats['jac_checked'] += 1
            if (jacobi(u, n) == -1) != has0 or jacobi(u, n) != jacobi(v, n):
                viol.append(('P4b', n, F, u))
        # P5
        for m in range(2, 10):
            ds = decomp(n, F, m)
            if any(f % m == 0 for f in F) != bool(ds):
                viol.append(('P5x', n, F, m))
            for (X, Y, Z) in ds:
                stats['dec'] += 1
                if Fraction(1, X) + Fraction(1, Y) + Fraction(1, Z) != Fraction(m, n):
                    viol.append(('P5', n, F, m))
        # P7
        if n % 3 and not any(f % 3 == 0 for f in F):
            viol.append(('P7', n, F))
        if has0:
            stats['good'] += 1
            anygood = True
    if is_sq:
        stats['squares'] += 1
        stats['sq_points'] += len(pts)
        if anygood:
            viol.append(('P6', n))
    elif not anygood:
        (stats['primes_no_good'] if is_prime else stats['nonsq_no_good']).append(n)
    if is_prime:
        stats['primes'] += 1

print(f"n = 1 (mod 4), 5 <= n < {LIMIT}: {stats['n']} values ({stats['primes']} primes, {stats['squares']} odd squares)")
print(f"points of T_n checked: {stats['points']}; with an entry = 0 mod 4: {stats['good']}")
print(f"residue classes of (y,x,u,z,v) mod 4 that occur: {len(stats['classes'])}; without a 0: {len(stats['bad_classes'])}"
      f" -> {sorted(stats['bad_classes'])}")
print(f"classical friezes mod 4: {sorted(CLASSICAL)}")
print(f"explicit decompositions m/n (m = 2..9) verified exactly: {stats['dec']}")
print(f"Jacobi criterion (z even) checked on {stats['jac_checked']} points")
print(f"odd squares: {stats['squares']} values, {stats['sq_points']} points, none with an entry = 0 mod 4")
print(f"primes with no good point: {stats['primes_no_good']}")
print(f"non-square composites with no good point: {stats['nonsq_no_good']}")
print(f"VIOLATIONS: {len(viol)}")
for w in viol[:20]:
    print("   ", w)
