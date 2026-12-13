"""Brief 132: re-certify all 4,148 n of [218,243,025, 4,583,103,525) with THIS audit's thmB.py (independent alpha,
vertex-backtracking Z, Sturm), using only the rule sets recorded by Brief 127 (pass_2e9/pass_2e10; tag II = BFF's
phi with hub 3; T = scan2.template rule list; S = explicit rules). Rule (a, S): a modulus with support exactly S
and v_{p_a} = 1 is mapped to m / p_a; first matching rule in list order."""
import sys, ast, time
sys.path.insert(0, '../beyond-bff-data')
from fractions import Fraction as Fr
from thmB import factor, divisors, support, vexp, bound
from scan2 import template                         # only to regenerate the recorded T rule list
def phi_rules(N, fac, rules):
    out = {}
    for m in divisors(N):
        S = support(m, fac); out[m] = m
        for a, T in rules:
            if T == S and vexp(m, fac[a][0]) == 1: out[m] = m // fac[a][0]; break
    return out
rec = {}
for f in ('../beyond-bff-data/pass_2e9.txt', '../beyond-bff-data/pass_2e10.txt'):
    for line in open(f):
        t = line.split(maxsplit=2); rec[int(t[0])] = (t[1], t[2] if len(t) > 2 else None)
ok = bad = 0; zmin = None; t0 = time.time(); tags = {}
for n in map(int, open('list_exact.txt')):
    fac = factor(n); tag, R = rec[n]; m = len(fac); tags[tag] = tags.get(tag, 0) + 1
    rules = [(0, frozenset([0, i])) for i in range(1, m)] if tag == 'II' else \
            template(fac) if tag == 'T' else [(a, frozenset(S)) for a, S in ast.literal_eval(R)]
    b = bound(n, fac, phi_rules(n, fac, rules))
    if b is None: bad += 1; print('NOT CERTIFIED', n, tag, flush=True)
    else:
        ok += 1; Y = 1
        if zmin is None or b < zmin[0]: zmin = (b, n, tag)
print('certified', ok, 'failures', bad, 'tags', tags, 'min guarantee prod(y)Z(1) = %.1f at %d (%s)' % (float(zmin[0]), zmin[1], zmin[2]),
      '%.0fs' % (time.time() - t0))
