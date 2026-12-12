# Type II congruence test: n is covered if n ≡ -e (mod 4ab) for some a, b ≥ 1 with e | a + b.
# (Then d = (n + e)/(4ab), c = (a + b)/e solve n·c + a + b = 4abcd.)
# Measures how many hard-class primes below X pass with a·b ≤ B.   usage: typeii_cover.py X B
import sys, math

X, B = int(sys.argv[1]), int(sys.argv[2])
EXC = {1, 121, 169, 289, 361, 529}

# For each modulus m = 4ab, the set of residues -e mod m that are covered.
cov = {}
for a in range(1, B + 1):
    for b in range(a, B // a + 1):
        m = 4 * a * b
        s = cov.setdefault(m, set())
        for e in range(1, a + b + 1):
            if (a + b) % e == 0: s.add((-e) % m)
mods = sorted(cov)

sieve = bytearray([1]) * (X + 1); sieve[0] = sieve[1] = 0
for i in range(2, math.isqrt(X) + 1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(range(i*i, X + 1, i)))

rest = [p for p in range(2, X + 1) if sieve[p] and p % 840 in EXC]
hard = len(rest)
for m in mods:                     # small moduli first; the remaining list shrinks fast
    s = cov[m]
    rest = [p for p in rest if p % m not in s]
    if not rest: break
esc, first = len(rest), rest[:15]
print(f"ab <= {B}: hard primes < {X}: {hard}, not covered by Type II congruences: {esc} ({esc/hard:.3%})")
print("first:", first)
