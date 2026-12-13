"""Independent re-check of tuples_k*.json: (1) every Shearer generator re-certified exactly from its printed rule
set (Fractions + Sturm), density generators re-checked; (2) coverage: every sorted k-tuple of odd primes <= BOUND
is either in NE, or has a prefix in OPEN (k-1 primes, any last), or dominates (coordinatewise >=) a generator."""
import sys, json, itertools
from fractions import Fraction as Fr
from families import certify
k = int(sys.argv[1]); BOUND = int(sys.argv[2]); D = json.load(open('tuples_k%d.json' % k))
def parse(T, s):
    idx = {p: i for i, p in enumerate(T)}; R = []
    for tok in s.split():
        a, S = tok.split(':'); R.append((idx[int(a)], frozenset(idx[int(x)] for x in S.strip('{}').split(','))))
    return R
gens = []
for T, kind, z, s in D['G']:
    T = tuple(T)
    if kind == 'density':
        x = Fr(1)
        for q in T: x *= Fr(q, q-1)
        assert x < 2
    else:
        zz, ok, _ = certify(list(T), parse(T, s)); assert ok and str(zz) == z, T
    gens.append(T)
print('generators re-certified:', len(gens))
NE = {tuple(t) for t in D['NE']}; OPEN = {tuple(t) for t in D['OPEN'] if not isinstance(t[-1], str)}
assert not any(isinstance(t[-1], str) for t in D['OPEN']), 'search hit LIM'
P = [p for p in range(3, BOUND+1, 2) if all(p % q for q in range(3, int(p**.5)+1, 2))]
cnt = 0
for T in itertools.combinations(P, k):
    cnt += 1
    if T in NE or T[:-1] in OPEN: continue
    assert any(all(a >= b for a, b in zip(T, g)) for g in gens), T
print('coverage checked on all', cnt, 'sorted %d-tuples of odd primes <= %d' % (k, BOUND))
