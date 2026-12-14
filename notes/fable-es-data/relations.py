#!/usr/bin/env python3
"""relations.py -- is there an exact (Kronecker-Hurwitz type) identity for the frieze counts?  (notes/fable-es.md, section 3.2)

Input: pent-primes-0.tsv (from `./pent 0 LIMIT PLIM`: for each prime p = 1 mod 4, |T_p|, #good and the 64 class counts of
(x, y, z) mod 4) and classno.tsv (from classno: h(-4kp), k = 1, 2, 3, 5, 6, 7, 10).

Columns of the matrix (one row per prime p < PMAX):
   the 11 swap-orbits of the 20 residue classes of T_p mod 4            (c_1 .. c_11)
   1, h(-4p), h(-8p), h(-12p), h(-20p), h(-24p), h(-28p), h(-40p)
   tau(p+1), tau(p+2), tau(p+4), tau(2p+1), tau(4p+1), tau((p+3)/4), #{d | p+1 : d = 3 mod 4}, #{d | p+4 : d = 3 mod 4}
The exact rank over a large prime field (two different primes) is compared with the number of columns: full column rank
means that NO linear relation with rational coefficients holds among these quantities, in particular no identity
"(integer combination of the class counts) = (combination of class numbers and divisor counts)".
Also: parity statistics of the class counts and of the full solution counts f, f_I, f_II of the census (Brief 137).
"""
import sys, gzip, glob, os
from math import isqrt

PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 20000


def tau(n):
    t = 0
    for d in range(1, isqrt(n) + 1):
        if n % d == 0:
            t += 1 if d * d == n else 2
    return t


def ndiv3(n):
    return sum(1 for d in range(1, n + 1, 2) if n % d == 0 and d % 4 == 3) if n < 10 ** 6 else None


def rank_mod(rows, q):
    A = [[v % q for v in r] for r in rows]
    rk = 0
    ncol = len(A[0])
    for c in range(ncol):
        piv = next((i for i in range(rk, len(A)) if A[i][c]), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        inv = pow(A[rk][c], q - 2, q)
        A[rk] = [(v * inv) % q for v in A[rk]]
        for i in range(len(A)):
            if i != rk and A[i][c]:
                f = A[i][c]
                A[i] = [(a - f * b) % q for a, b in zip(A[i], A[rk])]
        rk += 1
    return rk


cls = {}
for l in open('pent-primes-0.tsv'):
    t = l.split('\t')
    p = int(t[0])
    if p < PMAX:
        cls[p] = dict(hard=int(t[1]), T=int(t[2]), G=int(t[3]), c=[int(v) for v in t[4:68]])
hh = {}
for l in open('classno.tsv'):
    t = [int(v) for v in l.split()]
    hh[t[0]] = t[1:]
ps = sorted(p for p in cls if p in hh)
# the 20 classes and their swap orbits
occ = sorted({i for p in ps for i in range(64) if cls[p]['c'][i]})
tri = [(i >> 4, (i >> 2) & 3, i & 3) for i in occ]
orbits = []
seen = set()
for (a, b, c) in tri:
    if (a, b, c) in seen:
        continue
    seen.add((a, b, c)); seen.add((b, a, c))
    orbits.append(sorted({(a, b, c), (b, a, c)}))
print(f"primes p = 1 (mod 4), p < {PMAX}: {len(ps)};  residue classes that occur: {len(tri)};  swap orbits: {len(orbits)}")
print("orbits:", orbits)
rows = []
for p in ps:
    c = cls[p]['c']
    oc = [sum(c[a * 16 + b * 4 + z] for (a, b, z) in o) for o in orbits]
    assert sum(oc) == cls[p]['T']
    arith = [1] + hh[p] + [tau(p + 1), tau(p + 2), tau(p + 4), tau(2 * p + 1), tau(4 * p + 1), tau((p + 3) // 4),
                           sum(1 for d in range(3, p + 2, 4) if (p + 1) % d == 0), sum(1 for d in range(3, p + 5, 4) if (p + 4) % d == 0)]
    rows.append(oc + arith)
ncol = len(rows[0])
for q in (2 ** 61 - 1, 10 ** 9 + 7):
    print(f"rank over F_q, q = {q}: {rank_mod(rows, q)} of {ncol} columns ({len(rows)} rows)")
# the same for the hard primes only, and for the coarser vector (bad, good-by-type)
hard_rows = [r for p, r in zip(ps, rows) if cls[p]['hard']]
if len(hard_rows) > ncol:
    print(f"hard primes only: rank {rank_mod(hard_rows, 2 ** 61 - 1)} of {ncol} columns ({len(hard_rows)} rows)")
# parity statistics of the orbit counts
print("parity of the orbit counts (number of primes with an odd count):")
for j, o in enumerate(orbits):
    odd = sum(r[j] & 1 for r in rows)
    print(f"   {o}: odd for {odd} of {len(rows)}")
bad = [sum(r[j] for j, o in enumerate(orbits) if o[0] in ((1, 1, 3), (1, 2, 2), (2, 3, 1))) for r in rows]
good = [cls[p]['G'] for p in ps]
print(f"#bad points odd: {sum(b & 1 for b in bad)} of {len(ps)};  #good points odd: {sum(g & 1 for g in good)};  (#good/2) odd: {sum((g // 2) & 1 for g in good)}")
# census: parity of the full solution counts
files = [f for f in ('../es-census-data/full-1e5.out',) if os.path.exists(f)] + sorted(glob.glob('../es-census-data/full-1e6?.out.gz'))
P = {}
for fn in files:
    op = gzip.open if fn.endswith('.gz') else open
    with op(fn, 'rt') as fh:
        for l in fh:
            if l.startswith('P '):
                t = l.split()
                P[int(t[1])] = (int(t[3]), int(t[4]))        # f_II, f_I
if P:
    n = len(P)
    fII = [v[0] for v in P.values()]; fI = [v[1] for v in P.values()]; f = [a + b for a, b in zip(fII, fI)]
    print(f"census (Brief 137), {n} hard primes < {max(P) + 1}: f odd for {sum(x & 1 for x in f)}, f_II odd for {sum(x & 1 for x in fII)}, f_I odd for {sum(x & 1 for x in fI)}")
    for m in (3, 4):
        print(f"   f mod {m}: {[sum(1 for x in f if x % m == r) for r in range(m)]}")
