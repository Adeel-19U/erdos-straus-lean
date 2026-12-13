"""Cross-checks (computed, exact): (1) ufinite reproduces Brief 127's Z(1) at N0 with BFF's rules;
(2) ubar(s) <= ubar^inf and ubar(s) is coordinatewise nondecreasing in each exponent, for random rule sets;
(3) ubar(s) -> ubar^inf (gap shrinks like p^-s)."""
import random, itertools
from fractions import Fraction as Fr
from families import *
from shearer_slab import Zpoly, ev
P0 = [3,5,7,11,13,17,19]; s0 = [3,2,1,1,1,1,1]
u = ufinite(P0, s0, bff_rules(7)); z = ev(Zpoly(u, 7), Fr(1))
assert z == Fr(105124, 3828825), z; print('N0 BFF Z(1) =', z, 'OK')
rng = random.Random(7); checks = 0
for trial in range(60):
    n = rng.choice([3,4,5]); primes = sorted(rng.sample([3,5,7,11,13,17,19,23], n))
    allr = all_rules(primes); rules = []
    for r in rng.sample(allr, rng.randint(0, min(6, len(allr)))):
        if all(x[1] != r[1] for x in rules): rules.append(r)
    ul = ulimit(primes, rules)
    if ul is None: continue
    for _ in range(4):
        exps = [rng.randint(1, 3) for _ in primes]
        uf = ufinite(primes, exps, rules)
        assert uf is not None
        for I in uf: assert uf[I] <= ul[I], (primes, rules, exps, I)
        for j in range(n):          # monotone in s_j
            e2 = exps[:]; e2[j] += 1; uf2 = ufinite(primes, e2, rules)
            for I in uf: assert uf[I] <= uf2[I]; checks += 1
print('domination + monotonicity checks passed:', checks)
# convergence at a single support, BFF rules on {3,5,7}
for s in range(1, 9):
    uf = ufinite([3,5,7], [s, s, s], bff_rules(3)); ul = ulimit([3,5,7], bff_rules(3))
    print(s, max(float(ul[I] - uf[I]) for I in ul))
