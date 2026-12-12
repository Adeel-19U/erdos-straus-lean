"""sunit_xc.py -- cross-check sunit_strip against Brief 27's pr_split.                       [computed]
For each point "tau q1,q2" compare all witness classes with both T-parts <= L:
  pr_split L (every hit printed)   vs   sunit_strip in both orientations, restricted to T-parts <= L.
Build first (pr_split.c is on research-notes; print every hit instead of the first six):
  git show origin/research-notes:scripts/analysis/pr_split.c | sed 's/if(hits<=6)/if(1)/' > /tmp/pr_split_all.c
  gcc -O3 -march=native -o /tmp/pr_split /tmp/pr_split_all.c -lm
  gcc -O3 -march=native -o /tmp/strip sunit_strip.c -lm
usage: python3 sunit_xc.py L points.txt"""
import subprocess, re, sys, math
L = int(sys.argv[1]); pts = [l.split()[:2] for l in open(sys.argv[2])]
tot = [0, 0, 0]
for tau, ts in pts:
    T = [int(x) for x in ts.split(',')]
    out = subprocess.run(['/tmp/pr_split', str(L)], input=f"{tau} {ts}\n", capture_output=True, text=True).stdout
    P = {(ty, min(int(a), int(b)), max(int(a), int(b)), int(e))
         for ty, a, b, e in re.findall(r'\[(II|I) A=\d+ B=\d+ a=(\d+) b=(\d+) e=(\d+)', out)}
    S = set()
    for qa, qb in [(T[0], T[1]), (T[1], T[0])]:
        am = int(math.log(L) / math.log(qa) + 1e-9)
        o = subprocess.run(['/tmp/strip', tau, str(qa), str(qb), str(am)], capture_output=True, text=True).stdout
        for ty, A, B, a, b, e in re.findall(r'HIT (II|I) A=(\d+) B=(\d+) a=(\d+) b=(\d+) e=(\d+)', o):
            A, B, a, b, e = map(int, (A, B, a, b, e))
            if A <= L and B <= L:
                S.add((ty, min(a, b), max(a, b), e))
    miss, extra = P - S, S - P
    tot[0] += len(P); tot[1] += len(miss); tot[2] += len(extra)
    if miss or extra:
        print(tau, ts, 'MISS', sorted(miss)[:3], 'EXTRA', sorted(extra)[:3])
print('points', len(pts), 'pr_split classes', tot[0], 'missed by strip', tot[1], 'extra', tot[2])
