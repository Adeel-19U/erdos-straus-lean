#!/usr/bin/env python3
"""Mirror of Erdos7.go2 / bff2Range (erdos7/Erdos7/BFF2Range.lean, Brief 123). A guide, not a proof: the kernel
re-runs the same search. Like scripts/e7_bff1range.py (Brief 116), but a leaf n = m * p^s with psi(n) >= 1 is
also accepted when BFF II's g(w, z) < 2 for the labelling by increasing primes (p1 = smallest prime, labels 2..5 the
next four; needs omega(n) >= 5 and 3 not among labels 2..5). Prints whether the search closes for [1, N), the number of
calls of go2, the number of leaves certified by g, and the leaves that neither psi nor g closes.

    python3 scripts/e7_bff2range.py 11486476 218243025 218243027
"""
import sys
from fractions import Fraction as Fr

sys.setrecursionlimit(100000)


def prime(p):
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def xbar(p, s):
    return Fr(p**s - 1, (p - 2) * p**s + 1)


def z1bar(p, s):
    return Fr(p**(s - 1) - 1, (p - 2) * p**s + 1)


def zbar(p, s):
    return Fr(p**s - 1, (p - 3) * p**s + 2)


def gval(l):
    """g(w, z) for the labelled list l = [(p1, s1), (p2, s2), ...] (eq. II.1.11)."""
    (p1, s1), rest = l[0], l[1:]
    w, z1 = xbar(p1, s1), z1bar(p1, s1)
    P, S = Fr(1), Fr(0)
    for p, s in rest:
        P *= 1 + zbar(p, s)
        S += zbar(p, s)
    z2, z3, z4, z5 = (zbar(*rest[i]) for i in range(4))
    return (1 + w) * P - w - (1 + w - z1) * S - z1 * (3 * z2 * z3 * z4 + 3 * z2 * z3 * z5 + 2 * z2 * z4 * z5 + z3 * z4 * z5)


def gcheck(l):
    return len(l) >= 5 and all(l[i][0] != 3 for i in range(1, 5)) and gval(l) < 2


def run(N):
    calls = 0
    gleaves = []
    fails = []

    def tcnt(m, p):
        t, x = 0, m
        while x * p < N:
            x *= p
            t += 1
        return t

    def gok(B, C, D, m, p):
        t, d = tcnt(m, p), p - 2
        return C * (d + 1) ** t * d < (2 * B + D) * d ** (t + 1) + t * B * d ** t

    def go(fs, B, C, D, m, p, s, pk):
        nonlocal calls
        calls += 1
        if gok(B, C, D, m, p) or N <= m * p:
            return True
        if not prime(p) or N <= m * pk:
            return go(fs, B, C, D, m, p + 2, 1, p + 2)
        a, b = pk - 1, (p - 2) * pk + 1
        B2, C2, D2 = B * b, C * (a + b), D * b + a * B
        fs2 = [(p, s)] + fs
        leaf = C2 < 2 * B2 + D2
        if not leaf:
            if gcheck(fs2[::-1]):
                gleaves.append(m * pk)
                leaf = True
            else:
                fails.append(m * pk)
        r1 = go(fs2, B2, C2, D2, m * pk, p + 2, 1, p + 2)
        r2 = go(fs, B, C, D, m, p, s + 1, pk * p)
        return leaf and r1 and r2

    ok = go([], 1, 1, 0, 1, 3, 1, 3)
    return ok, calls, sorted(gleaves), sorted(fails)


if __name__ == "__main__":
    for a in sys.argv[1:] or ["11486476", "218243025", "218243027"]:
        ok, calls, gl, fails = run(int(a))
        print(f"N={a}: closes={ok}, calls={calls}, g-leaves={len(gl)} {gl[:5]}, fails={fails[:10]}")
