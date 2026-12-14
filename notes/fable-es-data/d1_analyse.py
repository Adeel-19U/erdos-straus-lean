#!/usr/bin/env python3
"""d1_analyse.py -- test of the class-number main term for the d = 1 family (notes/fable-es.md, section 3.3).
Prediction (hyperbolic area of the target region x density of CM points of the non-principal genus):
    N1(p) ~ L(1, chi_{-4p}) (log p)^2 / (2 pi^2)        (unordered solutions, leading order).
Input: d1-primes.tsv from d1.c."""
import math, sys
rows = [l.split('\t') for l in open('d1-primes.tsv')]
D = [(int(r[0]), int(r[1]), int(r[2]), float(r[3]), int(r[4])) for r in rows]
def stats(sel, label):
    xs = [(n1, L * math.log(p) ** 2 / (2 * math.pi ** 2), L, math.log(p)) for (p, h, n1, L, e) in sel]
    n = len(xs)
    mN = sum(x[0] for x in xs) / n; mP = sum(x[1] for x in xs) / n; mL = sum(x[2] for x in xs) / n
    # Pearson correlation of N1/log^2 p with L
    u = [x[0] / x[3] ** 2 for x in xs]; v = [x[2] for x in xs]
    mu = sum(u) / n; mv = sum(v) / n
    cov = sum((a - mu) * (b - mv) for a, b in zip(u, v)) / n
    su = math.sqrt(sum((a - mu) ** 2 for a in u) / n); sv = math.sqrt(sum((b - mv) ** 2 for b in v) / n)
    var = sum((x[0] - mN) ** 2 for x in xs) / n
    zero = sum(1 for x in xs if x[0] == 0)
    print(f"{label:34s} n={n:7d}  mean N1={mN:7.3f}  predicted={mP:7.3f}  ratio={mN / mP:5.3f}  mean L={mL:5.3f}  corr(N1/log^2 p, L)={cov / (su * sv):5.3f}  var/mean={var / mN:5.2f}  N1=0: {zero}")
for lo, hi in ((10 ** 4, 10 ** 5), (10 ** 5, 10 ** 6), (10 ** 6, 3 * 10 ** 6), (3 * 10 ** 6, 10 ** 7)):
    sel = [d for d in D if lo <= d[0] < hi]
    if not sel: continue
    stats(sel, f"all p in [{lo:.0e},{hi:.0e})")
    stats([d for d in sel if d[1]], f"  hard p")
    stats([d for d in sel if not d[1]], f"  other p")
# binned by L
sel = [d for d in D if d[0] >= 10 ** 6]
print("binned by L (p >= 1e6): L-range, n, mean N1 / (log^2 p / (2 pi^2)), mean L")
for a, b in ((0, .5), (.5, .7), (.7, .9), (.9, 1.1), (1.1, 1.4), (1.4, 1.8), (1.8, 9)):
    s = [d for d in sel if a <= d[3] < b]
    if s:
        print(f"   [{a},{b}): n={len(s):6d}  {sum(d[2] / (math.log(d[0]) ** 2 / (2 * math.pi ** 2)) for d in s) / len(s):6.3f}  {sum(d[3] for d in s) / len(s):5.3f}")
