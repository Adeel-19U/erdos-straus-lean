"""Brief 83 checks (computed; guides, not proofs).
(1) Lemma D: for hard p, e = 3 (mod 4), odd prime q not dividing e with (q/e) = -1 and q | N_T(p, e),
    we have (p/q) = -1.  Also (q/e) = (-e/q) for every odd prime q not dividing e.
(2) Theorem B, S = {3}: share of hard p <= x with no prime factor = 2 (mod 3) below x^(1/4) in
    N_2 = (p+3)/4 and N_1 = (3p+1)/4, times (log x)^2 / (x / log x)... reported as count*(log x)^2/x.
Usage: python3 e1_unbounded_check.py 1000000
"""
import sys, math
from sympy import factorint, primerange, jacobi_symbol
EXC = {1, 121, 169, 289, 361, 529}
X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
ES = [e for e in range(3, 60) if e % 4 == 3]
# (q/e) = (-e/q)
for e in ES:
    for q in primerange(3, 2000):
        if e % q:
            assert jacobi_symbol(q, e) == jacobi_symbol((-e) % q, q), (e, q)
bad = checked = 0
hard = [p for p in primerange(2, X) if p % 840 in EXC]
for p in hard:
    for e in ES:
        for N in ((p + e) // 4, (e * p + 1) // 4):
            for q in factorint(N):
                if q > 2 and e % q and jacobi_symbol(q, e) == -1:
                    checked += 1
                    if jacobi_symbol(p, q) != -1:
                        bad += 1
print(f"hard primes < {X}: {len(hard)}; e in {ES[0]}..{ES[-1]}; P-prime factors checked {checked}; Lemma D failures {bad}")
for x in (10**4, 10**5, 10**6, X):
    if x > X: continue
    z = x ** 0.25
    cnt = 0
    for p in hard:
        if p > x: break
        ok = True
        for N in ((p + 3) // 4, (3 * p + 1) // 4):
            if any(q % 3 == 2 and q < z for q in factorint(N)):
                ok = False; break
        cnt += ok
    print(f"x={x}: #(N_1, N_2 free of primes = 2 mod 3 below x^(1/4)) = {cnt}; cnt*(log x)^2/x = {cnt*math.log(x)**2/x:.4f}")
# (3) parity: Omega_P(N_T(p, 3)) is even for every hard p; and how many of the Theorem-B primes at X
#     have no prime factor = 2 (mod 3) at all (so e_1 >= 7 and NoWitnessWith p 3).
z = X ** 0.25; odd = full = sifted = 0
for p in hard:
    fs = [factorint(N) for N in ((p + 3) // 4, (3 * p + 1) // 4)]
    om = [sum(k for q, k in f.items() if q % 3 == 2) for f in fs]
    odd += any(o % 2 for o in om)
    if all(not any(q % 3 == 2 and q < z for q in f) for f in fs):
        sifted += 1; full += all(o == 0 for o in om)
print(f"parity failures (odd Omega_P) {odd}; at x={X}: sifted {sifted}, of which no P-prime at all {full}")
