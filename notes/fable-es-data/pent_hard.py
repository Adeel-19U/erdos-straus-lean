#!/usr/bin/env python3
"""pent_hard.py -- the pentagon criterion on the project's hardest primes and on squares (notes/fable-es.md, sections 2.1 and 4).

    python3 pent_hard.py FILE [FILE ...]        one n per line (first field)

For each n = 1 (mod 4): search T_n = {(x, y, z): xyz = n + x + y, x <= y} in increasing x for
  - the first good point (some entry of F = (y, x, u, z, v), u = xz - 1, v = yz - 1, divisible by 4), and
  - the first point of each kind:  z (4 | z),  xy (4 | x or 4 | y),  uv (4 | u or 4 | v),
up to x <= XMAX (default 2000).  Every good point found is turned into a decomposition 4/n = 1/X + 1/Y + 1/Z and
checked exactly.  Prints one line per n and a summary.  Exact (sympy factorisation), not a sieve."""
import sys
from fractions import Fraction
from sympy import divisors, isprime
from math import isqrt
XMAX = 2000

def decomposition(n, x, y, z):
    u, v = x * z - 1, y * z - 1
    if z % 4 == 0: d = z // 4; return (d * x * y, n * d * y, n * d * x)
    if x % 4 == 0: d = x // 4; return (d * v, z * n * d, z * n * d * v)
    if y % 4 == 0: d = y // 4; return (d * u, z * n * d, z * n * d * u)
    if u % 4 == 0: d = u // 4; return (d * y, v * n * d, v * d * y)
    if v % 4 == 0: d = v // 4; return (d * x, u * n * d, u * d * x)
    return None

def search(n):
    first = None; kinds = {}
    for x in range(1, XMAX + 1):
        if (x - 1) * (x - 1) > n + 1: break
        for y in divisors(n + x):
            if y < x or (x * y - 1) == 0: continue
            if (n + x + y) % (x * y): continue          # z = (n + x + y)/(xy)
            z = (n + x + y) // (x * y)
            u, v = x * z - 1, y * z - 1
            assert y * u == x + n and x * z == u + 1 and u * v == n * z + 1 and z * y == v + 1 and v * x == y + n
            good = any(t % 4 == 0 for t in (x, y, z, u, v))
            assert good == ((n + x + y) * (n * z + 1) % 8 == 0)
            if good:
                X, Y, Z = decomposition(n, x, y, z)
                assert Fraction(1, X) + Fraction(1, Y) + Fraction(1, Z) == Fraction(4, n)
                if first is None: first = (x, y, z)
                if z % 4 == 0: kinds.setdefault('z', x)
                if x % 4 == 0 or y % 4 == 0: kinds.setdefault('xy', x)
                if u % 4 == 0 or v % 4 == 0: kinds.setdefault('uv', x)
        if first is not None and len(kinds) == 3: break
    return first, kinds

tot = nog = 0; worst = (0, 0); lack = {'z': 0, 'xy': 0, 'uv': 0}
for fn in sys.argv[1:]:
    for line in open(fn):
        f = line.split()
        if not f or not f[0].isdigit(): continue
        n = int(f[0])
        if n % 4 != 1: continue
        first, kinds = search(n)
        s = isqrt(n); kind = 'prime' if isprime(n) else ('square' if s * s == n else 'composite')
        tot += 1
        if first is None:
            nog += 1; print(f"{n} {kind}: NO good point with x <= {XMAX}" + (" (T_n exhausted)" if (XMAX - 1) ** 2 > n + 1 else ""))
        else:
            if first[0] > worst[0]: worst = (first[0], n)
            for k in lack:
                if k not in kinds: lack[k] += 1
            if len(sys.argv) > 2 or tot <= 12:
                print(f"{n} {kind}: first good point (x, y, z) = {first}; least x by kind: {kinds}")
print(f"SUMMARY: {tot} values, {nog} with no good point (x <= {XMAX}); largest least-x of a good point: {worst[0]} at n = {worst[1]}; "
      f"lacking a kind with x <= {XMAX}: {lack}")
