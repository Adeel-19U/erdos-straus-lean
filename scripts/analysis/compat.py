# Is the near-square set T(h, p) compatible with any class in Elsholtz and Tao's list of
# polynomially solvable classes (Prop. 1.9)? T(h, p) is the set of n with n ≡ h (mod 840·p)
# that are squares of units modulo every prime other than p. A class r mod m meets T in
# infinitely many primes iff it is compatible: r ≡ h modulo gcd(m, 840·p), and r is a nonzero
# quadratic residue modulo every odd prime q | m other than 3, 5, 7, p (for 3, 5, 7 and the
# power of 2 this follows from r ≡ h, since h ≡ 1 mod 840... checked below anyway).
# By the necessity part of Prop. 1.9, if no family class is compatible, then no class solvable
# by polynomials contains large primes of T, so no refinement of the covering method reaches T.
# Enumeration is bounded (parameters up to B), so "none found" is evidence, not proof.
#   usage: compat.py h p B [point]   (point: the profinite point ξ ≡ h mod 840p, ξ ≡ 1 at every other prime)
import sys
from math import gcd
from sympy import divisors, factorint, sqrt_mod

import os
h, p, B = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
H = int(os.environ.get("H", 840 * p))   # modulus of the fixed class h (default 840·p)

def qr(r, q): return r % q != 0 and pow(r % q, (q - 1) // 2, q) == 1

STRICT = len(sys.argv) > 4 and sys.argv[4] == "point"   # test the point ξ: ≡ 1 at every q ≠ p
def compatible(r, m):
    g = gcd(m, H)
    if (r - h) % g: return False
    for q, e in factorint(m).items():
        if q == p:
            if r % p == 0: return False
        elif STRICT:
            if r % (q ** e) != 1 % (q ** e): return False
        elif q == 2:
            if (e >= 3 and r % 8 != 1) or r % 2 == 0: return False
        elif not qr(r, q): return False
    return True

hits = {}
def hit(fam, r, m, par):
    if compatible(r % m, m):
        hits.setdefault(fam, []).append((m, r % m, par))

def inv(a, m):
    try: return pow(a, -1, m)
    except ValueError: return None

for a in range(1, B + 1):
    for d in range(1, B // a + 1):
        m = 4 * a * d
        if m > 4 * B: break
        for f in divisors(4 * a * a * d + 1):                       # I1
            hit("I1", -f, m, (a, d, f))
for a in range(1, B + 1):                                             # I4 and II1
    for b in range(1, B // a + 1):
        m = 4 * a * b
        for e in divisors(a + b):
            if gcd(e, m) == 1:
                hit("II1", -e, m, (a, b, e))
                hit("I4", -inv(e, m), m, (a, b, e))
for a in range(1, 60):                                                # II3: n ≡ -4a²d - e mod 4ade
    for d in range(1, 60):
        for e in range(1, B // (a * d) + 1):
            if gcd(4 * a * d, e) == 1:
                hit("II3", -4 * a * a * d - e, 4 * a * d * e, (a, d, e))
for a in range(1, 40):                                                # I2: n ≡ -f mod 4ac, n ≡ -c/a mod f
    for c in range(1, 40):
        for f in range(1, B // (a * c) + 1):
            if gcd(4 * a * c, f) != 1: continue
            ia = inv(a, f) if f > 1 else 0
            if f > 1 and ia is None: continue
            m1, m2 = 4 * a * c, f
            r2 = (-c * ia) % f if f > 1 else 0
            r = (-f) % m1
            # CRT
            t = ((r2 - r) * inv(m1, m2)) % m2 if m2 > 1 else 0
            hit("I2", r + m1 * t, m1 * m2, (a, c, f))
for c in range(1, 40):                                                # I3: n ≡ -f mod 4cd, n² ≡ -4c²d mod f
    for d in range(1, 40):
        for f in range(2, B // (c * d) + 1):
            if gcd(4 * c * d, f) != 1: continue
            roots = sqrt_mod((-4 * c * c * d) % f, f, all_roots=True) or []
            m1 = 4 * c * d
            for x in roots:
                r = (-f) % m1
                t = ((x - r) * inv(m1, f)) % f
                hit("I3", r + m1 * t, m1 * f, (c, d, f))
for a in range(1, 60):                                                # II2: n ≡ -4a²d mod f, 4ad | f+1
    for d in range(1, 60):
        k = 4 * a * d
        for f in range(k - 1, 40 * B, k):
            if f > 1: hit("II2", -4 * a * a * d, f, (a, d, f))

print(f"T(h={h} mod {H}, bad prime {p}), parameters up to {B}:")
for fam in ["I1", "I2", "I3", "I4", "II1", "II2", "II3"]:
    L = hits.get(fam, [])
    print(f"  {fam}: {len(L)} compatible classes" + (f", e.g. {L[:3]}" if L else ""))
