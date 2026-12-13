# Brief 92: sieve dimension kappa(R) for the sieve of notes/classB-sieve.md section 3.
# kappa = 11/2 (the eleven full residues of nonsq-b.md) + sum over coprime pairs (a, c) with a/c not one of the
# eleven ratios of |S(a, c)| / phi(4ac), S(a, c) = {-d mod 4ac : d | a + c, gcd(d, 4ac) = 1} (nonsq.md Lemma 1).
# usage: python3 scripts/analysis/classb_kappa.py   (prints kappa for 4ac <= M, M = 10^2 .. 10^5)
from math import gcd
from fractions import Fraction
FULL = {Fraction(p, q) for p, q in [(1,1),(2,1),(1,2),(4,1),(1,4),(3,1),(1,3),(7,1),(1,7),(15,1),(1,15)]}
def phi(n):
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            while m % p == 0: m //= p
            r -= r // p
        p += 1
    if m > 1: r -= r // m
    return r
def S(a, c):
    m = 4 * a * c
    return {(-d) % m for d in range(1, a + c + 1) if (a + c) % d == 0 and gcd(d, m) == 1}
k = Fraction(11, 2); M = 100; out = []
pairs = sorted((a * c, a, c) for a in range(1, 25001) for c in range(1, 25001 // a + 1) if gcd(a, c) == 1)
for ac, a, c in pairs:
    while 4 * ac > M:
        out.append((M, float(k))); M *= 10
    if Fraction(a, c) in FULL: continue
    k += Fraction(len(S(a, c)), phi(4 * ac))
if M <= 100000: out.append((M, float(k)))   # pairs enumerated only to ac <= 25000
for M, v in out: print(f'4ac <= {M:>6}: kappa = {v:.3f}')
