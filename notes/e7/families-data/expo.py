"""For a prime tuple S not excluded at the full limit: for each coordinate j, the largest b such that every
exponent vector with s_j <= b (all other exponents arbitrary) is excluded, i.e. the test passes at
(INF, ..., b, ..., INF). Exact certificate for that b, float screen (hill climb) for b+1."""
import sys
from families import *
BMAX = 15
for arg in sys.argv[1:]:
    P = [int(x) for x in arg.split(',')]; n = len(P); pool = [bff_rules(n), template(P)]
    line = []
    for j in range(n):
        last = None
        for b in range(1, BMAX + 1):
            e = [INF]*n; e[j] = b
            R, z = search_s(P, e, pool[-3:] + [bff_rules(n)], seed=b)
            if z <= 1e-9: break
            zz, ok = certify_s(P, e, R)
            if not ok: break
            last = (b, zz); pool.append(R)
        line.append('%d: %s' % (P[j], ('s<=%d (Z=%.5f)' % (last[0], float(last[1]))) if last else '-'))
        print(P, '|', line[-1], flush=True)
