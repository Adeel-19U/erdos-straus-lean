"""Cross-check of the scanner's Theorem B verdicts (exact 'region' test in C) against an independent exact
evaluation: Fractions + Sturm root count of Z(lambda) on [0,1] (bplus.py).  B0: no enlargement, B1: BFF's phi."""
import random, sys
from bplus import *
random.seed(7)
res = {}
for fn in ['range/res_N0_2e9.txt', 'range/res_2e9_2e10.txt']:
    for line in open(fn):
        w = line.split(); res[int(w[0])] = w[1]
ns = list(res)
sample = random.sample(ns, 400)
bad = 0; cnt = {'B0': 0, 'B1': 0, 'D': 0}
def bffphi(fac):
    ch = {}
    for e in divisors(fac):
        if e[0] == 1 and sum(1 for x in e[1:] if x) == 1: ch[e] = supp(e) & ~1
    return ch
for n in sample:
    fac = factor(n)
    r0 = theorem(fac, {}); ok0 = r0 is not None and sturm_pos(r0['P'])
    r1 = theorem(fac, bffphi(fac)); ok1 = r1 is not None and sturm_pos(r1['P'])
    want = res[n]
    cnt[want] += 1
    if want == 'B0' and not ok0: bad += 1; print('MISMATCH', n, want, ok0, ok1)
    if want == 'B1' and (ok0 or not ok1): bad += 1; print('MISMATCH', n, want, ok0, ok1)
    if want == 'D' and (ok0 or ok1): bad += 1; print('MISMATCH', n, want, ok0, ok1)
print('sample', len(sample), cnt, 'mismatches', bad)
# all D cases must fail both Theorem B tests (exact)
dn = [n for n in ns if res[n] == 'D']
m = 0
for n in dn:
    fac = factor(n)
    r0 = theorem(fac, {}); ok0 = r0 is not None and sturm_pos(r0['P'])
    r1 = theorem(fac, bffphi(fac)); ok1 = r1 is not None and sturm_pos(r1['P'])
    if ok0 or ok1: m += 1
print('D cases', len(dn), 'of which Theorem B (id or BFF) would pass:', m)
