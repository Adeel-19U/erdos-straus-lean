"""Stress test: Erdos's covering with least modulus 3 (divisors >= 3 of 120) exists, so for every multiple N <= 2040 of
120 and every Q | N with 2 <= Q <= 64, cells.c with -minmod 3 must never certify."""
import subprocess
viol = runs = deep = 0
for N in range(120, 2041, 120):
    for Q in range(2, 65):
        if N % Q: continue
        for E in ([], ['-enl'], ['-sym'], ['-enl', '-sym']):
            r = subprocess.run(['./cells', str(N), str(Q), '-minmod', '3', '-quiet', '-maxnodes', '20000'] + E, capture_output=True, text=True)
            last = r.stdout.strip().split('\n')[-1]; runs += 1
            if ': CERTIFIED' in last: viol += 1; print('VIOLATION', N, Q, E, last)
            if 'nodes' in last and int(last.split('nodes ')[1].split()[0]) > 2: deep += 1
print('runs', runs, 'violations', viol, 'runs with > 2 nodes', deep)
