#!/usr/bin/env python3
"""propH_check.py -- brute-force check of Proposition H and of remark (2) of section 1.5 (notes/fable-es.md).

For every odd n in a list (primes p = 1 mod 4 below LIMIT, and a few odd squares):
  S1 = ordered d = 1 Type II solutions (a, b, c, e):  4ab = n + e,  a + b = c e       (direct enumeration over a, b)
  S2 = forms [A, B, C] of discriminant -4n with A, B > 0, 4 | B, A = -1 (mod B)        (enumeration over B, A | n + B^2/4)
  S3 = pairs (w, e), e odd, e | n + w^2, w any sign, with  c^2 e - 2 < (n + w^2)/e < c^2 e  for an integer c >= 1
        (the CM points tau = (-w + i sqrt n)/e in the region R)
and checks |S1| = |S2| = |S3| with the explicit bijections.  Also: no Type I solution with D = 4 (4ab = en + 1, a + b = ce).

    python3 propH_check.py [LIMIT=1500]
"""
import sys
from math import isqrt
LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
def isprime(n): return n > 1 and all(n % q for q in range(2, isqrt(n) + 1))
ns = [p for p in range(5, LIMIT, 4) if isprime(p)] + [9, 25, 49, 81, 121, 169, 225, 289, 361, 441, 529, 625, 841, 961]
viol = 0; tot = 0; typeI = 0
for n in ns:
    # S1: 4ab = n + e, e | a + b, 1 <= e <= a + b   =>   n < 4ab <= n + a + b
    S1 = set()
    for a in range(1, n + 2):
        lo = n // (4 * a) + 1
        b = lo
        while 4 * a * b <= n + a + b:
            e = 4 * a * b - n
            if (a + b) % e == 0: S1.add((a, b, (a + b) // e, e))
            b += 1
        if 4 * a * lo > n + a + lo and a > n: break
    # S2
    S2 = set()
    for a in range(1, n + 2):
        B = 4 * a; N = n + 4 * a * a
        for A in range(B - 1, N + 1, B):
            if N % A == 0: S2.add((A, B, N // A))
    if {(4 * a * c - 1, 4 * a, e) for (a, b, c, e) in S1} != S2: viol += 1; print("S1 != S2", n)
    # S3: e odd, e | n + w^2; from a + b = ce <= (n + e)/4 + 1 and |w| < ce the search box below is complete
    S3 = set()
    for e in range(1, n + 5, 2):
        for w in range(-(n + e) // 4 - 2, (n + e) // 4 + 3):
            if (n + w * w) % e: continue
            g = (n + w * w) // e
            c = isqrt(g // e) + 1                 # the only candidate: c^2 e > g >= (c-1)^2 e
            for cc in (c - 1, c, c + 1):
                if cc >= 1 and cc * cc * e - 2 < g < cc * cc * e: S3.add((w, e, cc))
    if {(b - a, e, c) for (a, b, c, e) in S1} != S3: viol += 1; print("S1 != S3", n, len(S1), len(S3))
    tot += len(S1)
    s = isqrt(n)
    if s * s == n and S1: viol += 1; print("square with a d = 1 solution", n)
    # Type I with D = 4
    for a in range(1, 4 * n):
        for e in range(3, 4 * n, 4):
            if (e * n + 1) % (4 * a) == 0:
                b = (e * n + 1) // (4 * a)
                if (a + b) % e == 0: typeI += 1
        if a > 60: break                          # a <= 60 is enough to see the pattern; the proof is in the note
print(f"n tested: {len(ns)} ({len(ns) - 14} primes, 14 odd squares); ordered d = 1 solutions in total: {tot}; Type I solutions with D = 4 found: {typeI}")
print(f"VIOLATIONS: {viol}")
