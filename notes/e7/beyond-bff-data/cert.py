"""Brief 127 exact pass: for every n in [lo, hi) of the enum_psi list, re-test exactly: psi < 1 (BFF I), else
the recorded rule set (II / T / S from scan2.py) must give Z(lam*ubar) > 0 on [0,1] (Fractions, Sturm).
Exits non-zero on any n that is not certified."""
import sys, ast
from fractions import Fraction as Fr
from general import ubar, bff_rules, certify
from scan2 import template
sys.path.insert(0, '../bff-data')
from bffcheck import psi, parse
lst, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rec = {}
for f in sys.argv[4:]:
    for line in open(f):
        t = line.split(maxsplit=2); rec[int(t[0])] = (t[1], t[2] if len(t) > 2 else None)
ok = bad = I = 0; zmin = None
for line in open(lst):
    n, fac = parse(line)
    if not (lo <= n < hi): continue
    if psi(fac) < 1: I += 1; continue
    tag, R = rec.get(n, (None, None))
    m = len(fac)
    rules = bff_rules(fac, range(1, m)) if tag == 'II' else template(fac) if tag == 'T' else \
            [(a, frozenset(S)) for a, S in ast.literal_eval(R)] if tag == 'S' else None
    if rules is None: bad += 1; print('NO RECORD', n); continue
    z, good = certify(fac, rules)
    if good:
        ok += 1
        if zmin is None or z < zmin[0]: zmin = (z, n, tag)
    else: bad += 1; print('NOT CERTIFIED', n, tag, float(z))
print(f"[{lo},{hi}): BFF I {I}, certified BFF-Shearer {ok}, failures {bad}; min Z {float(zmin[0]):.6f} at {zmin[1]} ({zmin[2]})")
sys.exit(1 if bad else 0)
