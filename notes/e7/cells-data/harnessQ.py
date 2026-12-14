"""Soundness harness for cells.c: every N in Brief 132's table of exact minU (N <= 400, 50 N with a covering), every
Q | N with 2 <= Q <= 60, plain and -enl.  'CERTIFIED' on an N with minU = 0 (a covering exists) is a violation.
A sample of certificates is re-checked with checkQ.py."""
import re, subprocess, sys, random
tab = '../../e7/thmB-audit-data/falsify_2_400.out'
rows = []
for line in open(tab):
    m = re.match(r'\s*(\d+)\s+\S+\s+minU\s+(\d+)\s+(\S+)', line)
    if m: rows.append((int(m.group(1)), int(m.group(2))))
viol = claims = tested = covt = lim = 0; claimN = set(); certs = []
out = open('runs/harnessQ.out', 'w')
for N, mu in rows:
    for Q in range(2, 61):
        if N % Q: continue
        for E in ([], ['-enl'], ['-sym'], ['-enl', '-sym']):
            fn = f'runs/h/{N}_{Q}{"".join(E)}.txt'
            r = subprocess.run(['./cells', str(N), str(Q), '-quiet', '-maxnodes', '20000', '-emit', fn] + E, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]
            tested += 1; covt += (mu == 0)
            cert = ': CERTIFIED' in last
            lim += 'LIMIT' in last
            if cert:
                claims += 1; claimN.add(N); certs.append(fn)
                if mu == 0: viol += 1; print('VIOLATION', N, Q, E, flush=True)
            out.write(f'{N} Q {Q} {"".join(E) or "plain"} minU {mu} :: {last}\n')
print(len(rows), 'N;', sum(1 for r in rows if r[1] == 0), 'with a covering; runs', tested, '; on N with a covering', covt)
print('certified', claims, 'on', len(claimN), 'N; VIOLATIONS', viol, '; limit', lim)
print('N with minU>0 never certified:', sorted(set(N for N, mu in rows if mu > 0) - claimN))
random.seed(1); smp = random.sample(certs, min(150, len(certs)))
r = subprocess.run(['python3', 'checkQ.py'] + smp, capture_output=True, text=True)
print('checkQ on', len(smp), 'random certificates: VERIFIED', r.stdout.count('VERIFIED'), 'REJECTED', r.stdout.count('REJECTED'))
