#!/usr/bin/env python3
"""Sanity check of the switching-term density used in notes/thmA-constants.md (Brief 89).  [computed]

Among hard primes p <= x (p mod 840 in Mordell's classes) with N1 = (3p+1)/4 free of P-primes below z = x^alpha
(P = primes = 2 mod 3, excluding 2, 5), compare
    B0 = #{N2 = (p+3)/4 has no P-prime factor},
    B2 = #{N2 = m q1 q2, q1 <= q2 in P, q1 >= z, m P-free},
with the model ratio  B2/B0 = (1/4) iint_{R} mu^{-1/2} t1^{-1} t2^{-1} dmu dt1,
R = {mu >= 0, t1 >= a, t2 = 1 - mu - t1 >= t1},  a = log z / log N2,  logs normalised by log N2.
The model is asymptotic (finite-size corrections ~ 1/log), so agreement within tens of percent is what to expect;
the check is against slips by constant factors (2, sqrt(pi), ...).

Usage: python3 -I thmA_shape_check.py [x=1e8] [alpha=0.3]     (~1-2 min at 1e8, ~1 GB)
"""
import math
import sys

import numpy as np
from scipy import integrate

HARD = (1, 121, 169, 289, 361, 529)


def spf_sieve(n):
    spf = np.zeros(n + 1, dtype=np.int32)
    spf[1] = 1
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == 0:
            spf[i] = i
            blk = spf[i * i::i]
            mask = blk == 0
            blk[mask] = i
            spf[i * i::i] = blk
    rest = spf == 0
    spf[rest] = np.nonzero(rest)[0]
    return spf


def pprimes(n, spf):
    """P-prime factors of n with multiplicity (P: q = 2 mod 3, q != 2, 5)."""
    out = []
    while n > 1:
        q = int(spf[n])
        n //= q
        if q % 3 == 2 and q not in (2, 5):
            out.append(q)
    return out


def model_ratio(a):
    def inner(v):
        mu = v * v
        hi = (1 - mu) / 2
        if hi <= a:
            return 0.0
        return 2 * integrate.quad(lambda t1: 1 / (t1 * (1 - mu - t1)), a, hi)[0]
    return 0.25 * integrate.quad(inner, 0, math.sqrt(max(0, 1 - 2 * a)), limit=200)[0]


def main():
    x = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10 ** 8
    alpha = float(sys.argv[2]) if len(sys.argv) > 2 else 0.3
    z = x ** alpha
    L = x + 1
    spf = spf_sieve(L)
    b0 = b2 = other = base = 0
    logN = []
    for r in HARD:
        for p in range(r, x + 1, 840):
            if p < 2 or spf[p] != p:
                continue
            n1, n2 = (3 * p + 1) // 4, (p + 3) // 4
            if any(q < z for q in pprimes(n1, spf)):
                continue
            base += 1
            f2 = pprimes(n2, spf)
            if any(q < z for q in f2):
                continue
            if not f2:
                b0 += 1
                logN.append(math.log(n2))
            elif len(f2) == 2:
                b2 += 1
            else:
                other += 1
    lN = sum(logN) / len(logN)
    a = math.log(z) / lN
    pred = model_ratio(a)
    print(f"x={x:.0e} alpha={alpha} z={z:.1f}: hard p with N1 P-free below z: {base}")
    print(f"  N2 P-free (B0) = {b0}; N2 = m q1 q2 (B2) = {b2}; other (>= 4 large P-primes) = {other}")
    print(f"  B2/B0 = {b2 / b0:.4f};  model (1/4) iint, a = log z/log N2 = {a:.4f}: {pred:.4f};  ratio {b2 / b0 / pred:.3f}")


if __name__ == "__main__":
    main()
