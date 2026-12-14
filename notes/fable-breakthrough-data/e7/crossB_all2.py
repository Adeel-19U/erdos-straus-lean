"""Independent exact re-check (Fractions + Sturm on [0,1]) of every Theorem B verdict below the first open n."""
import sys, time
from bplus import *
B = 105411381075
LO = 22915517625
rows = []
for fn in ['range/res_N0_2e9.txt', 'range/res_2e9_2e10.txt', 'range/resB_2e11_00.txt', 'range/resB_2e11_01.txt']:
    for line in open(fn):
        w = line.split()
        if LO <= int(w[0]) < B and w[1] in ('B0', 'B1'): rows.append((int(w[0]), w[1]))
def bffphi(fac):
    ch = {}
    for e in divisors(fac):
        if e[0] == 1 and sum(1 for x in e[1:] if x) == 1: ch[e] = supp(e) & ~1
    return ch
t0 = time.time(); bad = 0; minz = (2, None)
for j, (n, want) in enumerate(sorted(rows)):
    fac = factor(n)
    r = theorem(fac, {} if want == 'B0' else bffphi(fac))
    ok = r is not None and sturm_pos(r['P'])
    if not ok: bad += 1; print('MISMATCH', n, want, flush=True)
    else:
        z = min(ev(r['P'], Fr(t, 16)) for t in range(17))
        if z < minz[0]: minz = (z, n)
    if j % 2000 == 0: print(j, len(rows), '%.0fs' % (time.time() - t0), flush=True)
print('re-checked', len(rows), 'Theorem B verdicts; mismatches', bad, '; smallest Z on the grid', float(minz[0]), 'at', minz[1], '; %.0fs' % (time.time() - t0))
