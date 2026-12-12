# Feasibility experiment for Ionascu–Wilson's computation mod M = 2,762,760 = 840·11·13·23.
# Counts the hard classes (r mod 840 in Mordell's six) covered by: a divisor 11, 13 or 23;
# a Type I/II congruence witness whose modulus divides M. Divisor-based enumeration, so it
# is fast for any M with few divisors.   usage: big_modulus.py [M]
import sys, time
EXC = {1, 121, 169, 289, 361, 529}
M = int(sys.argv[1]) if len(sys.argv) > 1 else 2762760

def divisors(m): return [d for d in range(1, int(m**0.5) + 1) if m % d == 0 for d in {d, m // d}]

t0 = time.time()
D = sorted(set(divisors(M)))
cov = set()          # residues mod M covered by some congruence test
tests = 0
for m in D:
    if m % 4: continue
    q = m // 4
    for a in [d for d in D if q % d == 0]:
        r1 = q // a
        for b in [d for d in D if r1 % d == 0]:
            if b < a: continue
            # Type II with modulus m = 4ab (requires b = r1, i.e. ab = q)
            if a * b == q:
                s = a + b
                for e in range(1, s + 1):
                    if s % e == 0:
                        tests += 1
                        base = (-e) % m
                        cov.update(range(base, M, m))
            # Type I with modulus m = 4abc, c = q/(ab)
            if r1 % b == 0:
                c = r1 // b
                tests += 1
                # n(a+b) ≡ -c (mod m): solve for n mod m
                for n0 in range(m):
                    if (n0 * (a + b) + c) % m == 0:
                        cov.update(range(n0, M, m))
assert M % 840 == 0, "M must be a multiple of 840"
hard = [r for r in range(M) if r % 840 in EXC]
# A prime p dividing M/840 divides every n in a class r with p | r; a solution for p scales up.
divs = {p for p in range(11, M // 840 + 1) if (M // 840) % p == 0 and all(p % k for k in range(2, p))}
left = [r for r in hard if r not in cov and not any(r % p == 0 for p in divs)]
print(f"M={M}: hard classes {len(hard)}, tests {tests}, uncovered after witnesses+divisors {len(left)}, "
      f"{time.time() - t0:.0f}s")
sq = {x * x % M for x in range(M)}
print("of those, squares mod M:", sum(r in sq for r in left), " non-squares:", sum(r not in sq for r in left))
print("first:", left[:12])
