# Type ab, all levels (notes/xi5-all-levels.md §3).  After the reduction to al = 0 (Lemma 3.1), a type-ab class
# containing xi(tau) at modulus Z = 17^j gives a positive solution of the equation below, with
# Z = (a1 + tau c1)/mu (II1, I2A) or (tau a1 + c1)/mu (I4).  This script lists ALL solutions (the bounds are proved
# in §3.3) and the moduli Z they force.  Exhaustive within those bounds; a [computed] step of a [paper] proof.
# usage: python3 xi_ab_moduli.py
# Enumerate every positive solution of
#   4 mu k a1 b1 c1 = Ba a1 + Bc c1,   II1: (Ba, Bc) = (b1 + mu, tau b1 + mu),  I4: (Ba, Bc) = (tau b1 + mu, b1 + mu)
# and the modulus Z = (a1 + tau c1)/mu (II1) or (tau a1 + c1)/mu (I4) it forces.  Bounds (notes §3):
#   min(a1, c1) <= 2;  either 4 mu k >= tau + 2 (then mu <= 4, k <= 2, b1 <= 8) or mu k <= 2 and b1 <= 2(1 + 2(16 + 7)) = 94.
# We search a superset: mu, k <= 12, b1 <= 3000, and check by brute force that min(a1,c1) <= 2 is not missing anything.
from fractions import Fraction
from math import gcd
def is17pow(Z):
    if Z < 17: return False
    while Z % 17 == 0: Z //= 17
    return Z == 1
res = []
for tau in (5, 7):
  for form in ('II1', 'I4'):
    sols = set()
    for mu in range(1, 13):
      for k in range(1, 13):
        for b1 in range(1, 3001):
          M = 4*mu*k*b1
          Ba, Bc = (b1+mu, tau*b1+mu) if form == 'II1' else (tau*b1+mu, b1+mu)
          for m in (1, 2):
            # a1 = m
            den = M*m - Bc
            if den > 0 and (Ba*m) % den == 0: sols.add((mu, k, b1, m, Ba*m//den))
            # c1 = m
            den = M*m - Ba
            if den > 0 and (Bc*m) % den == 0: sols.add((mu, k, b1, Bc*m//den, m))
    # brute-force cross-check on a box: no solution with min(a1, c1) >= 3
    for mu in range(1, 6):
      for k in range(1, 4):
        for b1 in range(1, 120):
          M = 4*mu*k*b1; Ba, Bc = (b1+mu, tau*b1+mu) if form == 'II1' else (tau*b1+mu, b1+mu)
          for a1 in range(1, 60):
            den = M*a1 - Bc
            if den > 0 and (Ba*a1) % den == 0:
              c1 = Ba*a1//den; assert min(a1, c1) <= 2 and (mu, k, b1, a1, c1) in sols, (tau, form, mu, k, b1, a1, c1)
    for (mu, k, b1, a1, c1) in sorted(sols):
      num = a1 + tau*c1 if form == 'II1' else tau*a1 + c1
      if num % mu: continue
      Z = num // mu
      e = 4*a1*b1*k - 1
      assert a1 + Z*b1 == c1*e     # the core equation holds
      res.append((tau, form, Z, mu, k, a1, b1, c1, e, is17pow(Z)))
for tau in (5, 7):
  for form in ('II1', 'I4'):
    R = [r for r in res if r[0] == tau and r[1] == form]
    print(f"tau={tau} {form}: {len(R)} solutions; moduli Z = {sorted(set(r[2] for r in R))}; powers of 17: {[r for r in R if r[9]]}")
