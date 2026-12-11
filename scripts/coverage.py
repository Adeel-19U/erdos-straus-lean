# Coverage of the six hard classes by ES_covered (exact density), and hard primes it misses.
# usage: coverage.py DATA_DIR [X]      (DATA_DIR holds f11.json ... f43.json from families3.py)
import json, math, sys
from congruence_cover import tests, witness, EXC

D = sys.argv[1]; X = int(sys.argv[2]) if len(sys.argv) > 2 else 20000000
QS = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
SUB = {}
for q in QS:
    M = 840 * q; T = tests(M); QR = {a * a % q for a in range(1, q)}
    poly = {f["r"] for f in json.load(open(f"{D}/f{q}.json"))}
    SUB[q] = {r for r in range(M) if r % 840 in EXC and r % q not in QR and r % q
              and (witness(r, T) or r in poly)}

uncov = []
for e in sorted(EXC):                     # residues mod different primes are independent (CRT)
    f = 1.0
    for q in QS:
        good = {t for t in range(q)
                if t == 0 or next(r for r in range(e, 840 * q, 840) if r % q == t) in SUB[q]}
        f *= 1 - len(good) / q
    uncov.append(f)
print(f"covered fraction of the hard classes: {1 - sum(uncov) / 6:.4f}")
print(f"integers not covered for infinitely many n: {sum(uncov) / 840 * 1e5:.1f} per 100,000")

s = bytearray([1]) * (X + 1); s[0] = s[1] = 0
for i in range(2, math.isqrt(X) + 1):
    if s[i]: s[i*i::i] = bytearray(len(range(i*i, X + 1, i)))
hard = [p for p in range(2, X + 1) if s[p] and p % 840 in EXC]
esc = [p for p in hard if not any(p % (840 * q) in SUB[q] for q in QS)]
print(f"hard primes below {X}: {len(hard)}, not covered by ES_covered: {len(esc)}; first: {esc[:10]}")
