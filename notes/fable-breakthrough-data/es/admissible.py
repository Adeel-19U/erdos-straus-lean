"""(a) as worded: for a prime p = 1 (mod 4) and e = 3 (mod 4) with (e/p) = -1 ('admissible'), N = (p+e)/4 satisfies
(N/p) = (e/p) = -1, so N has a prime factor q with (q/p) = -1 (to an odd power).  Least admissible e for p < 2*10^7."""
from sympy import primerange, factorint
import math
worst = (0, None, None); cnt = 0; over = []
mx_e = (0, None)
for p in primerange(5, 20_000_000):
    if p % 4 != 1: continue
    cnt += 1
    e = 3
    while pow(e, (p - 1) // 2, p) != p - 1: e += 4
    if e > mx_e[0]: mx_e = (e, p)
    r = e / math.sqrt(p)
    if r > worst[0]: worst = (r, p, e)
    if e * e > p: over.append((p, e))
print('primes p = 1 mod 4 below 2e7:', cnt)
print('largest least admissible e:', mx_e, '; largest e/sqrt(p):', worst)
print('primes with least admissible e > sqrt(p):', over)
# spot check of the non-residue prime factor
import random
random.seed(1)
ok = 0
for p in random.sample([q for q in primerange(10**6, 2 * 10**6) if q % 4 == 1], 300):
    e = 3
    while pow(e, (p - 1) // 2, p) != p - 1: e += 4
    N = (p + e) // 4
    f = factorint(N)
    nonres = [q for q, m in f.items() if pow(q, (p - 1) // 2, p) == p - 1 and m % 2 == 1]
    ok += bool(nonres)
print('spot check: 300 primes, (p+e)/4 has a prime factor q with (q/p) = -1 to an odd power in', ok, 'cases')
