"""Soundness harness for the general-cell Theorem D: for every N in Brief 132's table and every Q | N with
1 < Q <= 60 (and Q | N), 'certified' must imply minU(N) > 0."""
import re, time, sys
from thmD2 import decide, factor
tab = '../../e7/thmB-audit-data/falsify_2_400.out'
rows = []
for line in open(tab):
    m = re.match(r'\s*(\d+)\s+\S+\s+minU\s+(\d+)\s+(\S+)', line)
    if m: rows.append((int(m.group(1)), int(m.group(2)), m.group(3)))
viol = claims = tested = covt = 0; t0 = time.time(); claimN = set(); lim = 0
out = open('harnessD2.out', 'w')
for N, mu, st in rows:
    for Q in range(2, 61):
        if N % Q: continue
        r, stt = decide(N, Q, maxnodes=400, tlimit=20)
        tested += 1; covt += (mu == 0)
        if stt.get('reason') == 'limit': lim += 1
        if r:
            claims += 1; claimN.add(N)
            if mu == 0: viol += 1; print('VIOLATION', N, Q, flush=True)
        out.write(f"{N} Q {Q} minU {mu} {st} certified {r} {stt}\n")
    out.flush()
print(len(rows), 'N;', sum(1 for r in rows if r[1] == 0), 'with a covering;', 'pairs (N,Q) tested', tested, '; on N with a covering', covt)
print('exclusion claims', claims, 'on', len(claimN), 'N; violations', viol, '; node/time-limited', lim, '; %.0fs' % (time.time() - t0))
print('N with minU>0 never certified:', sorted(set(N for N, mu, st in rows if mu > 0) - claimN))
