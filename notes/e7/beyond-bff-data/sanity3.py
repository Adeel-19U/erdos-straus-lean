"""Brief 127: greedy coverings on N with 5 primes vs the optimised BFF-Shearer lower bound (must be <=)."""
import random
from sanity2 import lb
from general import search
from shearer_slab import fac_of
from sanity import greedy_uncovered
rng = random.Random(3)
for N in [15015, 45045]:
    rules, _ = search(fac_of(N)); b = lb(N, rules)
    g = min(greedy_uncovered(N, rng) for _ in range(6))
    print(N, 'bound', None if b is None else float(b), 'greedy min uncovered', g, 'ok' if b is None or b <= g else '*** VIOLATION ***')
