# Brief 92: independent check of classb_sieve.c for tau <= X.
# For every tau <= X and each of the 11 full residues r = p/q, factors N = q*tau + p completely (spf sieve), takes
# EVERY odd prime l | N, l not dividing pq, with Legendre (-pq/l) = -1 (Euler's criterion, not the C code's
# character table), builds the explicit (a, c, d) of nonsq-b.md's Proposition and checks Lemma 1 and (*) in exact
# integers. Then compares the list of class-B non-square survivors with the C output.
# usage: python3 scripts/analysis/classb_sieve_check.py X survivors_file   (the file from ./cbs K file, K >= log10 X)
import sys
sys.path.insert(0, 'scripts/analysis')
from math import isqrt
from nonsq_b import RS, spf_sieve, factor, rep, check, clsB
X = int(sys.argv[1]); spf = spf_sieve(15 * X + 15)
c_list = [int(s) for s in open(sys.argv[2]) if s.strip() and int(s) <= X]
surv = []; pairs = 0
for t in range(1, X + 1):
    hit = False
    for p, q in RS:
        for l in factor(q * t + p, spf):
            if l == 2 or (p * q) % l == 0: continue
            if pow((-p * q) % l, (l - 1) // 2, l) == l - 1:
                check(t, l, *rep(l, p, q)); pairs += 1; hit = True
    sq = isqrt(t) ** 2 == t
    assert not (sq and hit), t                       # Brief 55
    if not hit and not sq:
        assert clsB(t), t                            # class A is always hit (Theorem 2)
        surv.append(t)
print(f'X = {X}: {pairs} (tau, l) pairs built and checked; no square hit; class A always hit')
print(f'  class-B non-square survivors: {len(surv)}; C list agrees: {surv == c_list}')
