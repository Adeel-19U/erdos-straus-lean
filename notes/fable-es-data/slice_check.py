#!/usr/bin/env python3
"""slice_check.py -- the pentagon is the a = 1 / c = 1 slice of the hexagon (notes/fable-es.md, section 1.1/1.2).

For every prime p = 1 (mod 4) below LIMIT: the set of decompositions 4/p = 1/X + 1/Y + 1/Z produced by the good points
of T_p (five identities of section 1.2 with m = 4) is compared with the set produced by the primitive hexagon friezes
with 4 | D and (min(a, b) = 1 or c = 1), enumerated independently by hex_check.friezes_II / friezes_I.
Also: the map point -> (a, b, c, e, D) of the table in section 1.1 is checked to land on a frieze of the stated kind.

    python3 slice_check.py [LIMIT=400]
"""
import sys
from math import gcd, isqrt
from fractions import Fraction
import hex_check as H
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 400
viol = 0; tot = 0
for p in range(5, LIMIT, 4):
    if any(p % q == 0 for q in range(2, isqrt(p) + 1)): continue
    # pentagon side
    P = set()
    for x in range(1, 2 * p + 3):
        for y in range(1, 2 * p + 3):
            if (p + x + y) % (x * y): continue
            z = (p + x + y) // (x * y); u, v = x * z - 1, y * z - 1
            # table of section 1.1: the five hexagon data
            for typ, (a, b, c, e, D) in (('II', (x, y, 1, x + y, z)), ('II', (1, v, z, y, x)), ('II', (1, u, z, x, y)),
                                         ('I', (1, v, y, z, u)), ('I', (1, u, x, z, v))):
                ok = (a + b == c * e) and (a * b * D == (p + e if typ == 'II' else e * p + 1))
                if not ok: viol += 1; print("table", p, x, y, z, typ)
            decs = []
            if z % 4 == 0: d = z // 4; decs.append((d * x * y, p * d * y, p * d * x))
            if x % 4 == 0: d = x // 4; decs.append((d * v, z * p * d, z * p * d * v))
            if y % 4 == 0: d = y // 4; decs.append((d * u, z * p * d, z * p * d * u))
            if u % 4 == 0: d = u // 4; decs.append((d * y, v * p * d, v * d * y))
            if v % 4 == 0: d = v // 4; decs.append((d * x, u * p * d, u * d * x))
            for t in decs:
                assert sum(Fraction(1, X) for X in t) == Fraction(4, p)
                P.add(tuple(sorted(t)))
    # hexagon side
    Hx = set()
    for typ, fr in (('II', H.friezes_II(p)), ('I', H.friezes_I(p))):
        for (a, b, c, e, D) in fr:
            if D % 4 or gcd(gcd(a, b), c) != 1: continue
            if not (min(a, b) == 1 or (c == 1 and typ == 'II')): continue
            d = D // 4
            t = (a * b * d, a * c * d * p, b * c * d * p) if typ == 'II' else (a * b * d * p, a * c * d, b * c * d)
            Hx.add(tuple(sorted(t)))
    tot += len(P)
    if P != Hx: viol += 1; print("MISMATCH", p, len(P), len(Hx), sorted(P ^ Hx)[:3])
print(f"primes p = 1 (mod 4) below {LIMIT}: decompositions from good pentagon points in total {tot}; VIOLATIONS: {viol}")
