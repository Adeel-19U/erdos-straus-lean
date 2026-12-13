#!/usr/bin/env python3
"""Does the integer mechanism (CORE §2: hard primes are squares modulo many small moduli)
hold over F_q[t]?  For all monic irreducible P of degree d (A = t), record kmin(P) and
how many monic irreducible Q of degree <= 2 (Q != t) have (P/Q) = 1.  [computed]
usage: residues.py q d"""
import sys, json, os
sys.path.insert(0, '.')
from es_ffield import setup, monic_polys, kmin
q, d = int(sys.argv[1]), int(sys.argv[2])
F, R, elems = setup(q)
units = [e for e in elems if not e.is_zero()]
A = R([F(0), F(1)])
Qs = [Q for k in (1, 2) for Q in monic_polys(R, elems, k) if Q.is_irreducible() and Q != A]
def leg(P, Q):
    e = (q**Q.degree() - 1) // 2
    r = P % Q
    res, b = R(1), r
    while e:
        if e & 1: res = (res * b) % Q
        b = (b * b) % Q; e >>= 1
    return 1 if res == R(1) else -1
rows = []
for P in monic_polys(R, elems, d):
    if not P.is_irreducible() or P == A: continue
    k, _ = kmin(R, elems, units, A, P)
    nres = sum(leg(P, Q) == 1 for Q in Qs)
    c0 = str(-P % A)
    rows.append((str(P), -1 if k is None else k, nres, c0))
json.dump(dict(q=q, d=d, nQ=len(Qs), rows=rows), open(f'res_q{q}_d{d}.json', 'w'))
from collections import defaultdict
g = defaultdict(list)
for P, k, n, c0 in rows: g[k].append(n)
print('q', q, 'd', d, 'number of Q', len(Qs))
for k in sorted(g): print(' kmin', k, 'count', len(g[k]), 'mean #residue Q', round(sum(g[k])/len(g[k]), 2))
gc = defaultdict(lambda: defaultdict(int))
for P, k, n, c0 in rows: gc[c0][k] += 1
for c0 in sorted(gc): print(' N0 = -P(0) =', c0, dict(sorted(gc[c0].items())))
sys.stdout.flush(); os._exit(0)
