#!/usr/bin/env python3
"""Brief 77 (notes/he-uniform.md): numbers for the uniform (log x)^C bound.

Prints
  * c0 = (1/4) prod_{p odd} (1 + 1/(p(p-1))) and the fitted constant c1 in
    sigma(S_E) = c0 log E + c1 + o(1);
  * the main-term exponent  kappa * log(log z / log Q0)  of Theorem U for a few x, C, delta
    (z = x^{1/(20 kappa)}, log Q0 = (log x)^delta), to show how far the bound is from
    being numerically meaningful;
  * the crossover with Trybushnyi's exp(-(log x)^{3/4}/8689).
Runs in a few seconds. Labels: computed (the constants), heuristic (ignoring o(1) terms).
"""
import math

def phi_table(n):
    ph = list(range(n + 1))
    for p in range(2, n + 1):
        if ph[p] == p:
            for m in range(p, n + 1, p):
                ph[m] -= ph[m] // p
    return ph

def primes_upto(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, int(n ** .5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]

N = 2 * 10 ** 6
ph = phi_table(N)
prod = 1.0
for p in primes_upto(N)[1:]:
    prod *= 1 + 1 / (p * (p - 1))
c0 = prod / 4
sig, checkpoints = 0.0, {10 ** k for k in range(2, 7)} | {N}
fits = []
for e in range(3, N + 1, 4):
    sig += 1 / ph[e]
    if e + 1 in checkpoints or e + 3 in checkpoints:
        fits.append((e, sig, sig - c0 * math.log(e)))
print(f"c0 = {c0:.5f}   2*c0 = {2*c0:.5f}")
for e, s, c1 in fits:
    print(f"E={e:>8}  sigma={s:.4f}  sigma - c0 log E = {c1:+.4f}")
c1 = fits[-1][2]

def sigma(E):
    return c0 * math.log(E) + c1

print("\nTheorem U main-term exponent (bound = x * exp(-expo), ignoring o(1)):")
print(" log10 x   C  delta   E=(log x)^C   kappa    expo    0.648*C*(loglog x)^2")
for lx10 in (10, 20, 50, 100, 1000, 10 ** 6):
    lx = lx10 * math.log(10)
    L = math.log(lx)
    for C in (1, 2):
        for d in (0.1,):
            E = lx ** C
            kap = 1 + 2 * sigma(E)
            logz = lx / (20 * kap)
            logQ0 = lx ** d
            expo = kap * math.log(logz / logQ0) if logz > logQ0 else float('nan')
            print(f" {lx10:>7}  {C}  {d:.1f}  {E:12.4g}  {kap:6.2f}  {expo:8.2f}  {2*c0*C*L*L:8.2f}")

print("\nCrossover with Trybushnyi exp(-(log x)^{3/4}/8689) (leading terms only):")
for C in (1, 2, 5):
    f = lambda u: (u ** 0.75) / 8689 - 2 * c0 * C * math.log(u) ** 2
    lo, hi = 10.0, 1e40
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        if f(mid) > 0: hi = mid
        else: lo = mid
    print(f" C={C}: Trybushnyi's bound is smaller once log x > {hi:.3g}")
