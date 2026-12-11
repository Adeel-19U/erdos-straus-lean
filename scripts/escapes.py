# Which hard-class primes below X escape the infinite theorems (mordell + ES_covered)?
# usage: escapes.py X data_dir
import json, sys, math

X = int(sys.argv[1]); D = sys.argv[2]
EXC = {1, 121, 169, 289, 361, 529}
QS = [11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
SUB = {q: {f["r"] for f in json.load(open(f"{D}/f{q}.json"))} for q in QS}

sieve = bytearray([1]) * (X + 1); sieve[0] = sieve[1] = 0
for i in range(2, math.isqrt(X) + 1):
    if sieve[i]: sieve[i*i::i] = bytearray(len(range(i*i, X + 1, i)))

hard = esc = 0; escapes = []
for p in range(2, X + 1):
    if not sieve[p] or p % 840 not in EXC: continue
    hard += 1
    if any(p % (840*q) in SUB[q] for q in QS): continue
    esc += 1
    if len(escapes) < 30: escapes.append(p)
print(f"hard primes < {X}: {hard}, escaping ES_covered: {esc} ({esc/hard:.2%})")
print("first escapes:", escapes)
