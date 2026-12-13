"""Brief 127: adversarial sanity check of general.py. For small N with known exact minU (Brief 97), optimise the
enlargement rules to MAXIMISE Z, then check prod(y_i)*Z <= minU (uncovered >= |S| Z >= prod y_i * Z).
Also random rule sets. Any violation would mean a bug or a false lemma."""
import random
from fractions import Fraction as Fr
from general import ubar, search, certify, all_rules, zfloat
from shearer_slab import fac_of, Zpoly, ev, positive_on_01
from general import alphas

known = {105:35,135:43,165:63,189:71,315:74,375:157,495:138,525:155,585:170,693:230,735:231,945:191,1575:314,4725:791}
def lb(N, rules):
    fac = fac_of(N); al = alphas(fac, rules)
    y = [p**s - al.get(frozenset([i]), 0) for i, (p, s) in enumerate(fac)]
    u = ubar(fac, rules, True)
    if u is None: return None
    P = Zpoly(u, len(fac))
    if not (ev(P, Fr(1)) > 0 and positive_on_01(P)): return None
    Y = 1
    for v in y: Y *= v
    return Y * ev(P, Fr(1))
bad = 0; rng = random.Random(5)
for N, m in known.items():
    fac = fac_of(N); best = None
    rules, _ = search(fac)
    cands = [rules, []] + [rng.sample(all_rules(len(fac)), rng.randint(0, min(6, len(all_rules(len(fac)))))) for _ in range(30)]
    for r in cands:
        # keep one rule per support
        seen = {}; 
        for a, S in r: seen[S] = (a, S)
        b = lb(N, list(seen.values()))
        if b is not None and (best is None or b > best): best = b
    flag = best is not None and best > m
    bad += flag
    print(N, 'max lower bound found %.2f' % float(best or 0), 'exact minU', m, '*** VIOLATION ***' if flag else 'ok')
print('violations:', bad)
