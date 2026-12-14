"""Random brute-force tests of the two ingredients of Theorem D on tiny product spaces.
(1) Shearer in block form: if the load (alpha_B) is in the region (F > 0 after adding one index set at a time)
    then EVERY family of blocks with those counts leaves at least F points uncovered  (tested on random families).
(2) Lemma L: u0 in the region, extra X >= 0; if the tangent L(X) = F(u0) - sum_B X_B G[V\\B](u0) > 0 then
    u0 + X is in the region and F(u0 + X) >= L(X)."""
import random, itertools
from thmD import computeG
random.seed(12345)
def in_region(alpha, q, k):
    full = (1 << k) - 1
    al = [0] * (full + 1)
    for B in range(1, full + 1):
        if alpha[B]:
            al[B] = alpha[B]
            if computeG(al, q, k)[full] <= 0: return False
    return True
def region_by_scaling(alpha, q, k):
    # independent definition: Z(lambda * alpha) > 0 for lambda in [0,1] (fine rational grid), all coordinates subsets
    from fractions import Fraction as Fr
    full = (1 << k) - 1
    for j in range(0, 2001):
        lam = Fr(j, 2000)
        if computeG([lam * a for a in alpha], q, k)[full] <= 0: return False
    return True
t1 = v1 = t2 = v2 = t3 = v3 = 0
for trial in range(4000):
    k = random.choice([2, 3, 3, 4])
    q = [random.choice([2, 3, 4, 5, 7]) for _ in range(k)]
    full = (1 << k) - 1
    pts = list(itertools.product(*[range(x) for x in q]))
    # random family of blocks
    blocks = []
    alpha = [0] * (full + 1)
    for _ in range(random.randint(1, 7)):
        B = random.randint(1, full)
        vals = tuple(random.randrange(q[i]) if B >> i & 1 else None for i in range(k))
        blocks.append((B, vals)); alpha[B] += 1
    if in_region(alpha, q, k):
        t1 += 1
        F = computeG(alpha, q, k)[full]
        unc = sum(1 for x in pts if not any(all(v is None or x[i] == v for i, v in enumerate(vals)) for B, vals in blocks))
        if unc < F: v1 += 1; print('VIOLATION (1)', q, blocks, F, unc)
    # consistency of the two region tests
    if trial % 8 == 0:
        t3 += 1
        if in_region(alpha, q, k) != region_by_scaling(alpha, q, k): v3 += 1; print('REGION MISMATCH', q, alpha)
    # Lemma L
    u0 = [0] * (full + 1)
    for _ in range(random.randint(0, 4)): u0[random.randint(1, full)] += 1
    if not in_region(u0, q, k): continue
    X = [0] * (full + 1)
    for _ in range(random.randint(1, 4)): X[random.randint(1, full)] += 1
    G = computeG(u0, q, k)
    L = G[full] - sum(X[B] * G[full ^ B] for B in range(1, full + 1))
    if L > 0:
        t2 += 1
        tot = [a + b for a, b in zip(u0, X)]
        if not in_region(tot, q, k) or computeG(tot, q, k)[full] < L: v2 += 1; print('VIOLATION (2)', q, u0, X)
print('Shearer-in-blocks tests', t1, 'violations', v1, '| Lemma L tests', t2, 'violations', v2, '| region-test consistency', t3, 'mismatches', v3)
