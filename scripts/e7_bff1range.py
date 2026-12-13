#!/usr/bin/env python3
"""Mirror of Erdos7.go / bffRange (erdos7/Erdos7/BFF1Range.lean, Brief 116). A guide, not a proof: the kernel
re-runs the same search. Prints whether the search closes for N, the number of calls of `go`, and any leaf
n = m * p^s with psi(n) >= 1 (the first odd such n is 6,891,885 = 3^4*5*7*11*13*17, BFF I's frontier).

    python3 scripts/e7_bff1range.py 6891885      # True, 698 calls
    python3 scripts/e7_bff1range.py 6891887      # False, fails at 6891885
"""
import sys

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


def run(N):
    calls = 0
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

    def go(B, C, D, m, p, pk):
        nonlocal calls
        calls += 1
        if gok(B, C, D, m, p) or N <= m * p:
            return True
        if not prime(p) or N <= m * pk:
            return go(B, C, D, m, p + 2, p + 2)
        a, b = pk - 1, (p - 2) * pk + 1
        B2, C2, D2 = B * b, C * (a + b), D * b + a * B
        leaf = C2 < 2 * B2 + D2
        if not leaf:
            fails.append(m * pk)
        r1 = go(B2, C2, D2, m * pk, p + 2, p + 2)
        r2 = go(B, C, D, m, p, pk * p)
        return leaf and r1 and r2

    ok = go(1, 1, 0, 1, 3, 3)
    return ok, calls, sorted(fails)


if __name__ == "__main__":
    for a in sys.argv[1:] or ["1000000", "6891885", "6891887"]:
        ok, calls, fails = run(int(a))
        print(f"N={a}: closes={ok}, calls={calls}, psi>=1 leaves={fails[:10]}")
