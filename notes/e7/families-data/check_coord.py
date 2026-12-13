"""ucoord (closed form) == ufinite (divisor enumeration) on random primes/exponents/rules; INF == ulimit."""
import random
from families import *
rng = random.Random(3); c = 0
for t in range(150):
    n = rng.choice([2,3,4]); primes = sorted(rng.sample([3,5,7,11,13], n)); allr = all_rules(primes); R = []
    for r in rng.sample(allr, rng.randint(0, len(allr))):
        if all(x[1] != r[1] for x in R): R.append(r)
    if ulimit(primes, R) is None: continue
    exps = [rng.randint(1, 3) for _ in primes]
    assert ucoord(primes, exps, R) == ufinite(primes, exps, R), (primes, exps, R)
    assert ucoord(primes, [INF]*n, R) == ulimit(primes, R); c += 1
print('closed form agrees with enumeration on', c, 'random cases')
