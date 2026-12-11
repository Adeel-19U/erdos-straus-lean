# Split each listed class r mod M0 = 2,762,760 into q classes mod q·M0 and report which listed
# classes have every piece in an Elsholtz–Tao family class whose modulus divides q·M0 (pieces
# divisible by a new prime q count as covered, since then q | n). Search guide only.
#   usage: split_search.py q listed.json
import json, sys
from math import gcd
from collections import defaultdict
from sympy import divisors as sdiv
M0 = int(sys.argv[3]) if len(sys.argv) > 3 else 2762760; q = int(sys.argv[1]); M = M0 * q
L = json.load(open(sys.argv[2]))
D = sdiv(M)
def inv(a, m):
    try: return pow(a, -1, m)
    except ValueError: return None
S = defaultdict(set)   # modulus -> residues
for m in D:
    if m % 4 == 0:
        qq = m // 4
        for a in sdiv(qq):
            d = qq // a
            for f in sdiv(4*a*a*d+1): S[m].add((-f) % m)          # I1
            b = d; s = a + b
            for e in [x for x in sdiv(s) if gcd(x, 4*a*b) == 1]:
                S[m].add((-e) % m)                                  # II1
                ie = inv(e, m)
                if ie is not None: S[m].add((-ie) % m)              # I4
        for a in sdiv(qq):
            for d in sdiv(qq // a):
                e = qq // (a*d)
                if gcd(4*a*d, e) == 1: S[m].add((-4*a*a*d - e) % m) # II3
    f = m
    for t in [x for x in sdiv(f+1) if x % 4 == 0]:
        ad = t // 4
        for a in sdiv(ad): S[f].add((-4*a*a*(ad//a)) % f)          # II2
    if m % 4 == 0:
        qq = m // 4
        for f in sdiv(qq):
            g = qq // f
            if gcd(4*g, f) != 1 or f == 1: continue
            for a in sdiv(g):
                c = g // a
                ia = inv(a, f)
                # I2: n ≡ -f (4g), n ≡ -c/a (f)
                t2 = (-c*ia) % f
                for n in range((-f) % (4*g), m, 4*g):
                    if n % f == t2: S[m].add(n)
                    if (n*n + 4*a*a*c) % f == 0: S[m].add(n)        # I3 with (c,d)=(a,c)
tests = sorted(S.items())
print("moduli", len(tests), "residues", sum(len(v) for v in S.values()), file=sys.stderr)
def hit(n):
    for m, R in tests:
        if n % m in R: return True
    return False
left = 0; full = []
for r in L:
    miss = [r + j*M0 for j in range(q) if (r + j*M0) % q and not hit(r + j*M0)]
    left += len(miss)
    if not miss: full.append(r)
print(q, "classes fully covered after split:", full, "remaining subclasses:", left)
