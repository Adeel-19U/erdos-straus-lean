# Elsholtz–Tao, Proposition 1.9 (arXiv:1107.1010): the residue-class families that are solvable
# by polynomials. For a modulus M, report which primitive classes r mod M (r ≡ 1 mod 4) lie in
# some family whose modulus divides M. Used only as a search guide: nothing here is trusted,
# every identity that ends up in Lean is checked there.
#   usage: et_families.py M [classes.json]
import json, sys
from math import gcd

M = int(sys.argv[1])
D = sorted({d for i in range(1, int(M**0.5) + 1) if M % i == 0 for d in (i, M // i)})
Dset = set(D)
def divs(m): return [d for d in D if m % d == 0] if m in Dset else [d for d in range(1, m + 1) if m % d == 0]
def inv(a, m):
    try: return pow(a, -1, m)
    except ValueError: return None

hits = {}        # r -> first family found
def mark(r, tag):
    hits.setdefault(r % M, tag)

for m in D:      # every family is a congruence modulo some m dividing M
    if m % 4 == 0:
        q = m // 4
        for a in divs(q):
            rest = q // a
            for d in divs(rest):
                if a * d != q: continue
                # Type I-1: n ≡ -f (mod 4ad), f | 4a²d + 1
                for f in [x for x in range(1, 4 * a * a * d + 2) if (4 * a * a * d + 1) % x == 0]:
                    for r in range((-f) % m, M, m): mark(r, ("I1", a, d, f))
            for b in divs(rest):
                if b < 1 or a * b != q: continue
                s = a + b
                for e in [x for x in range(1, s + 1) if s % x == 0 and gcd(x, 4 * a * b) == 1]:
                    # Type II-1: n ≡ -e (mod 4ab)
                    for r in range((-e) % m, M, m): mark(r, ("II1", a, b, e))
                    # Type I-4: n ≡ -1/e (mod 4ab)
                    ie = inv(e, m)
                    if ie is not None:
                        for r in range((-ie) % m, M, m): mark(r, ("I4", a, b, e))
    # Type II-2: n ≡ -4a²d (mod f) with f = m, 4ad | f + 1
    f = m
    for t in [x for x in range(1, f + 2) if (f + 1) % x == 0 and x % 4 == 0]:
        ad = t // 4
        for a in [x for x in range(1, ad + 1) if ad % x == 0]:
            d = ad // a
            for r in range((-4 * a * a * d) % f, M, f): mark(r, ("II2", a, d, f))
    # Type II-3: n ≡ -4a²d - e (mod 4ade), gcd(4ad, e) = 1
    if m % 4 == 0:
        q = m // 4
        for a in divs(q):
            for d in divs(q // a):
                e = q // (a * d)
                if gcd(4 * a * d, e) != 1: continue
                for r in range((-4 * a * a * d - e) % m, M, m): mark(r, ("II3", a, d, e))
    # Type I-2 and I-3: modulus 4·(ac or cd)·f with gcd(4ac, f) = 1
    if m % 4 == 0:
        q = m // 4
        for f in divs(q):
            g = q // f
            if gcd(4 * g, f) != 1: continue
            for a in divs(g):
                c = g // a
                # I-2: n ≡ -f (mod 4ac), n ≡ -c/a (mod f)
                ia = inv(a, f) if f > 1 else 0
                if ia is not None:
                    t2 = (-c * ia) % f if f > 1 else 0
                    for r in range((-f) % (4 * g), M, 4 * g):
                        if f == 1 or r % f == t2: mark(r, ("I2", a, c, f))
                # I-3 (with c := a, d := c here): n ≡ -f (mod 4cd), n² ≡ -4c²d (mod f)
                cc, dd = a, c
                for r in range((-f) % (4 * g), M, 4 * g):
                    if f == 1 or (r * r + 4 * cc * cc * dd) % f == 0: mark(r, ("I3", cc, dd, f))

prim = [r for r in range(M) if r % 4 == 1 and gcd(r, M) == 1]
sq = {x * x % M for x in range(M)}
cov = [r for r in prim if r in hits]
print(f"M={M}: primitive classes ≡1 mod 4: {len(prim)}, covered by a family: {len(cov)}, "
      f"uncovered: {len(prim) - len(cov)} (squares among uncovered: {sum(r in sq for r in prim if r not in hits)})")
if len(sys.argv) > 2:
    cls = json.load(open(sys.argv[2]))
    got = {r: hits[r] for r in cls if r in hits}
    print(f"of the {len(cls)} given classes, {len(got)} lie in a family; e.g. {list(got.items())[:5]}")
    json.dump({str(k): v for k, v in got.items()}, open(sys.argv[2].replace('.json', '_et.json'), 'w'))
