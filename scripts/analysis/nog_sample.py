# sample_primes.py -- random hard primes (p mod 840 in Mordell's classes) in [x, 2x). Usage: N x seed
import sys, random
from sympy import isprime
N, x, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
random.seed(seed); C = (1, 121, 169, 289, 361, 529); out = set()
while len(out) < N:
    n = random.randrange(x // 840, 2 * x // 840) * 840 + random.choice(C)
    if isprime(n): out.add(n)
print("\n".join(map(str, sorted(out))))
