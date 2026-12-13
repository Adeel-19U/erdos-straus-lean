"""Cross-check on Brief 127's per-n results: for a sample of recorded n (pass_2e9.txt, pass_2e10.txt), the closed form
ucoord gives exactly the same ubar (hence Z) as Brief 127's general.ubar (divisor enumeration), and ubar(s) <= ubar^inf."""
import sys, ast, random
sys.path.insert(0, '../beyond-bff-data')
from fractions import Fraction as Fr
from families import ucoord, ulimit
import general, scan2
from shearer_slab import fac_of
recs = []
for f in ('../beyond-bff-data/pass_2e9.txt', '../beyond-bff-data/pass_2e10.txt'):
    for line in open(f):
        t = line.split(maxsplit=2); recs.append((int(t[0]), t[1], t[2] if len(t) > 2 else None))
rng = random.Random(5); sample = [r for r in recs if r[1] != 'II'] + rng.sample([r for r in recs if r[1] == 'II'], 150)
c = 0
for n, tag, R in sample:
    fac = fac_of(n); m = len(fac); P = [p for p, _ in fac]; s = [e for _, e in fac]
    rules = general.bff_rules(fac, range(1, m)) if tag == 'II' else scan2.template(fac) if tag == 'T' else \
            [(a, frozenset(S)) for a, S in ast.literal_eval(R)]
    u1 = general.ubar(fac, rules, True); u2 = ucoord(P, s, rules, True)
    assert u1 == u2, n
    ul = ulimit(P, rules)
    if ul is not None: assert all(u2[I] <= ul[I] for I in u2)
    c += 1
print('Brief 127 records re-derived by the closed form:', c, '(all non-II records + 150 random II)')
