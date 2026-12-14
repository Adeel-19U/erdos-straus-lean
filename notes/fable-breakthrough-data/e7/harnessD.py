"""Soundness harness for Theorem D: on every N of Brief 132's table (exact minU by CP-SAT) and every hub p | N,
the method must never certify 'no covering' when minU = 0.  Also counts how often it certifies when minU > 0."""
import re, sys, time
from thmD import decide, factor
tab = '../../e7/thmB-audit-data/falsify_2_400.out'
rows = []
for line in open(tab):
    m = re.match(r'\s*(\d+)\s+\S+\s+minU\s+(\d+)\s+(\S+)', line)
    if m: rows.append((int(m.group(1)), int(m.group(2)), m.group(3)))
print(len(rows), 'N in the table;', sum(1 for r in rows if r[1] == 0), 'with minU = 0')
viol = 0; claims = 0; claimsN = set(); tested = 0; cov_tested = 0; t0 = time.time(); capped = 0
out = open('harnessD.out', 'w')
for N, mu, st in rows:
    for p, s in factor(N):
        stt = {}
        r = decide(N, p, maxnodes=3000, stats=stt)
        tested += 1
        if mu == 0: cov_tested += 1
        if stt.get('nodes', 0) > 3000: capped += 1
        if r:
            claims += 1; claimsN.add(N)
            if mu == 0:
                viol += 1; print('VIOLATION', N, p, flush=True)
        out.write(f"{N} hub {p} minU {mu} {st} certified {r} nodes {stt.get('nodes')}\n")
    out.flush()
print('pairs (N, hub) tested', tested, '; on N with a covering', cov_tested)
print('exclusion claims', claims, 'on', len(claimsN), 'N; violations', viol, '; node-capped', capped, '; time %.0fs' % (time.time() - t0))
nocert = [N for N, mu, st in rows if mu > 0 and N not in claimsN]
print('N with minU > 0 not certified by any hub:', len(nocert), nocert[:60])
