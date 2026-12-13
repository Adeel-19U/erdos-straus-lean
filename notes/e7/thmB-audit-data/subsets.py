"""Brief 132: Shearer needs Z_W(-q) > 0 for EVERY vertex subset W, not only Z_V(-lam q) > 0 on the segment.
Lemma (ii) of l410.md says the segment implies it, with Z_W >= Z_V. Check: exhaustively for small graphs, and on
random subsets at N0 = 218,243,025 with BFF's phi."""
import random
from fractions import Fraction as Fr
from thmB import factor, weights, zpoly, ev, phi_id, phi_bff, phi_random, bound
rng = random.Random(3); worst = 0; cnt = 0
for N in [1155, 1365, 1785, 3465, 4095, 5005, 15015]:
    fac = factor(N)
    for ph in [phi_id(N)] + [phi_bff(N, fac, h) for h in range(len(fac))] + [phi_random(N, rng, .5) for _ in range(20)]:
        if bound(N, fac, ph, exact=False) is None: continue
        y, u = weights(N, fac, ph); V = list(u); ZV = ev(zpoly(u), Fr(1))
        for mask in range(1 << len(V)) if len(V) <= 12 else [rng.getrandbits(len(V)) for _ in range(3000)]:
            sub = {V[j]: u[V[j]] for j in range(len(V)) if mask >> j & 1}
            ZW = ev(zpoly(sub), Fr(1)) if sub else Fr(1); cnt += 1
            if not ZW >= ZV > 0: worst += 1; print('FAIL', N, ph, sub)
N = 218243025; fac = factor(N); y, u = weights(N, fac, phi_bff(N, fac, 0)); V = list(u); ZV = ev(zpoly(u), Fr(1))
for _ in range(400):
    k = rng.random(); sub = {I: u[I] for I in V if rng.random() < k}
    ZW = ev(zpoly(sub), Fr(1)) if sub else Fr(1); cnt += 1
    if not ZW >= ZV > 0: worst += 1; print('FAIL N0')
print('subsets checked', cnt, 'failures', worst)
