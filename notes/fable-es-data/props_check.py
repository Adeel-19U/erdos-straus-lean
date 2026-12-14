#!/usr/bin/env python3
"""props_check.py -- numeric check of Lemma J, Proposition S (the Jacobi symbols carried by a good point) and of the
rotation statement of section 3.1 of notes/fable-es.md, on every point of T_n, n = 1 (mod 4), n < LIMIT.

    python3 props_check.py [LIMIT=4000]
"""
import sys
from math import gcd, isqrt
from sympy import jacobi_symbol as J, isprime
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 4000

def v2(m):
    k = 0
    while m % 2 == 0: m //= 2; k += 1
    return k, m

viol = 0; cnt = {'z': 0, 'x': 0, 'y': 0, 'u': 0, 'v': 0}; rot = 0; sq_good = 0; pts = 0; lemJ = 0
# Lemma J
for m in range(4, 400, 4):
    for t in range(1, 60):
        lemJ += 1
        if J(m, m * t - 1) != 1: viol += 1; print("LemmaJ", m, t)
for n in range(5, LIMIT, 4):
    two_n = 1 if n % 8 in (1, 7) else -1                      # (2/n)
    x = 1
    while (x - 1) * (x - 1) <= n + 1:
        y = 1
        while (x - 1) * (y - 1) <= n + 1 and y <= n + x:
            if (n + x + y) % (x * y) == 0:
                z = (n + x + y) // (x * y); u, v = x * z - 1, y * z - 1; pts += 1
                assert gcd(n, u * v) == 1
                good = any(t % 4 == 0 for t in (x, y, z, u, v))
                s = isqrt(n)
                if s * s == n and good: sq_good += 1
                if z % 4 == 0 or x % 4 == 0:
                    cnt['z' if z % 4 == 0 else 'x'] += 1
                    if not ((n + x) % u == 0 and u % 4 == 3 and J(n, u) == -1): viol += 1; print("S zx", n, x, y, z)
                if y % 4 == 0:
                    cnt['y'] += 1
                    if not ((n + y) % v == 0 and J(n, v) == -1): viol += 1; print("S y", n, x, y, z)
                for (w, name) in ((u, 'u'), (v, 'v')):
                    if w % 4 == 0:
                        cnt[name] += 1
                        k, w1 = v2(w)
                        if not ((n * z + 1) % w1 == 0 and z % 4 == 3 and J(n, w1) == -(two_n ** k)): viol += 1; print("S", name, n, x, y, z)
                # rotations of section 3.1 (n prime): rho = (x, pu, pz, v/p, y/p) etc. are never integral
                if isprime(n):
                    p = n
                    if (y % p == 0 and v % p == 0) or (x % p == 0 and u % p == 0) or (y % (p * p) == 0 and x % p == 0) or (x % (p * p) == 0 and y % p == 0):
                        rot += 1
            y += 1
        x += 1
print(f"Lemma J: {lemJ} cases; points of T_n, n = 1 (mod 4), n < {LIMIT}: {pts}")
print(f"Proposition S cases checked: {cnt}; good points on odd squares: {sq_good}; points of T_p with an integral rotation: {rot}")
print(f"VIOLATIONS: {viol}")
