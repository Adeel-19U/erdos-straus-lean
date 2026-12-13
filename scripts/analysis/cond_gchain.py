# Brief 52: heuristic size of the G-chain route (notes/conditional.md, section 3).
# G_l as in notes/hard-primes.md Theorem 1. Prints, for Y in a list, S(Y) = sum over primes
# 5 <= l <= Y of |G_l|/(l-1): the expected number of chain primes l <= Y with p mod l in G_l,
# if p mod l were uniform among the (l-1)/2 non-residues and half the l are non-residues.
import sys
from sympy import primerange, divisors
def G(l):
    out = set()
    for k in (1, 2, 3, 6):
        for a in divisors(k):
            b = (k // a) * l
            for e in divisors(a + b):
                if e % (4 * k) == 4 * k - 1:
                    out.add((-e) % l); out.add((-pow(e, -1, l)) % l)
    return out
Ys = [10**2, 10**3, 10**4, 10**5]
s, cnt, sz = 0.0, 0, 0
it = iter(Ys); Y = next(it)
for l in primerange(5, Ys[-1] + 1):
    while l > Y:
        print(Y, round(s, 3), round(sz / cnt, 2)); Y = next(it)
    g = len(G(l)); s += g / (l - 1); cnt += 1; sz += g
print(Y, round(s, 3), round(sz / cnt, 2))
