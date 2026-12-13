#!/usr/bin/env python3
"""Brief 47: independent direct search of witness classes containing xi_l(t) (t at l, 1 elsewhere).

A Type II witness (a, b, e), e | a + b, is the class n = -e (mod 4ab); a Type I witness is
n e = -1 (mod 4ab) (witOK kind 1 has modulus 4ab(a+b)/e, but n(a+b) + c = c(ne + 1), so the
condition is ne = -1 mod 4ab). The class contains xi_l(t) iff, with P the l-part of 4ab,
e = -1 mod 4ab/P and t = -e (II) / t = -1/e (I) mod P.  Exhaustive over ab <= N.
Search guide only, not a proof.

Output: dict (l, P, residue mod P, type) -> least (ab, a, b, e).
"""
import sys
from math import gcd

def factor_pp(m):
    """If m > 1 is a prime power l^v return (l, v), else None."""
    for l in range(2, int(m ** 0.5) + 2):
        if m % l == 0:
            v = 0
            while m % l == 0:
                m //= l; v += 1
            return (l, v) if m == 1 else None
    return (m, 1) if m > 1 else None

def divisors(n):
    ds = []
    i = 1
    while i * i <= n:
        if n % i == 0:
            ds.append(i)
            if i * i != n:
                ds.append(n // i)
        i += 1
    return ds

def search(N):
    best = {}
    for a in range(1, N + 1):
        for b in range(a, N // a + 1):
            M4 = 4 * a * b
            for e in divisors(a + b):
                g = gcd(e + 1, M4)
                pp = factor_pp(M4 // g)
                if pp is None:
                    continue  # M4 | e+1 impossible (e <= a+b < 4ab); otherwise two primes are not 1
                l, _ = pp
                P = 1
                m = M4
                while m % l == 0:
                    m //= l; P *= l
                # the l-free part m must divide e + 1
                if (e + 1) % m:
                    continue
                if gcd(e, l) != 1:
                    continue
                r2 = (-e) % P
                r1 = (-pow(e, -1, P)) % P
                for ty, r in (("II", r2), ("I", r1)):
                    key = (l, P, r, ty)
                    if key not in best or best[key][0] > a * b:
                        best[key] = (a * b, a, b, e)
    return best

if __name__ == "__main__":
    import pickle
    N = int(sys.argv[1])
    best = search(N)
    pickle.dump(best, open(sys.argv[2], "wb"))
    print(len(best), "classes")
