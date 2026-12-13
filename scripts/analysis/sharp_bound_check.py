"""sharp_bound_check.py (Brief 59): check notes/sharp-bound.md against every solution of (★), τ ≤ T.

Usage:  gcc -O2 -o za scripts/analysis/zlists_all.c && ./za 200 > /tmp/all.txt
        python3 scripts/analysis/sharp_bound_check.py /tmp/all.txt notes/zlists-data/zlists.txt
Checks (exact integer/rational arithmetic, no dependencies):
  * the solution list gives exactly the Z-lists of zlists.txt;
  * j = 4μka − τ ≥ 1, D = jb − μ ≥ 1, cD = a(μ + b) for every solution;
  * Theorem 1: 4(a + τc) ≤ μ(τ+1)(3τ+1); Theorem 2: τ ≢ 3 (mod 4) ⇒ 4(a + τc) ≤ μ(τ+2)(2τ+1);
  * the exact maxima: max Z = (τ+1)(3τ+1)/4 for τ ≡ 3, (τ+2)(2τ+1)/4 for τ ≡ 2 (mod 4);
  * Theorem 3: Z odd, gcd(Z, a) = 1, τ ≥ 3 ⇒ 4Z ≤ τ² + 6τ + 1, and the case formulas of §4;
  * the largest odd prime power ℓ^t (ℓ ∤ τ) in each Z-list.
"""
import sys
from fractions import Fraction as F
from math import gcd


def is_prime_power(n):
    if n < 2:
        return None
    p = 2
    while p * p <= n:
        if n % p == 0:
            while n % p == 0:
                n //= p
            return p if n == 1 else None
        p += 1
    return n


allf, zf = sys.argv[1], sys.argv[2]
Zl, T = {}, 0
nodd = 0
for line in open(allf):
    t, mu, k, a, b, c, num, d = map(int, line.split())
    T = max(T, t)
    j = 4 * mu * k * a - t
    D = j * b - mu
    assert j >= 1 and D >= 1 and c * D == a * (mu + b)
    assert 4 * (a + t * c) <= mu * (t + 1) * (3 * t + 1)
    if t % 4 != 3:
        assert 4 * (a + t * c) <= mu * (t + 2) * (2 * t + 1)
    if not d:
        continue
    Z = num // mu
    Zl.setdefault(t, set()).add(Z)
    if Z % 2 == 1 and gcd(Z, a) == 1:
        nodd += 1
        assert (mu * D) % a == 0
        m = mu * D // a
        assert Z == F(a, mu) + F(t * (mu + b), m)
        if mu == 1 and j == 1:
            assert m == 2 and c == a + 1 and Z == 4 * k * a * a + t
        if mu == 1 and j >= 2:
            assert Z == a * (1 + F(t, j)) + F(t * (j + 1), j * m)
        if mu == 2 and j == 1:
            assert m == 4 and Z == 4 * k * a * a + t
        if t >= 3:
            assert 4 * Z <= t * t + 6 * t + 1, (t, mu, k, a, b, c)
ref = {}
for line in open(zf):
    p = line.split('|')
    t = int(p[0].split()[1])
    if t <= T:
        ref[t] = set(map(int, p[1].split()[1:]))
for t in range(1, T + 1):
    assert Zl.get(t, set()) == ref[t], t
    mz = max(Zl.get(t, {0}))
    if t % 4 == 3:
        assert 4 * mz == (t + 1) * (3 * t + 1)
    if t % 4 == 2:
        assert 4 * mz == (t + 2) * (2 * t + 1)
bad = []
for t in range(1, T + 1):
    pp = [z for z in Zl.get(t, ()) if z % 2 and is_prime_power(z) and t % is_prime_power(z)]
    if pp and 4 * max(pp) > t * t + 6 * t + 1:
        bad.append((t, max(pp)))
print(f'tau <= {T}: Z-lists match; Theorems 1-3 and the case formulas hold '
      f'({nodd} solutions with Z odd, gcd(Z, a) = 1); odd prime powers above (τ²+6τ+1)/4: {bad}')
