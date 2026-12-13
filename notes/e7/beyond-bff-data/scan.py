"""Brief 127 scan: odd non-deficient n in [lo, hi) (file from enum_odd). Excluded if BFF I (psi < 1) or the
BFF-Shearer test (p1 = 3; Z(lam*ubar) > 0 on [0,1]). Also records BFF II best-forest for comparison.
Exact Fractions; root count on [0,1] by sympy (Sturm). A guide until certified."""
import sys
from fractions import Fraction as Fr
from shearer_slab import weights, Zpoly, ev, positive_on_01
sys.path.insert(0, '../bff-data')
from bffcheck import psi, parse
from bestforest import F_best

fn, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
t = exI = exS = exF = 0; surv = []; zmin = None
for line in open(fn):
    n, fac = parse(line)
    if not (lo <= n < hi): continue
    t += 1
    if psi(fac) < 1: exI += 1; continue
    assert fac[0][0] == 3
    if len(fac) >= 5:
        F, ok = F_best(fac)
        if ok and F < 1: exF += 1
    P = Zpoly(weights(fac, 'II'), len(fac))
    if ev(P, Fr(1)) > 0 and positive_on_01(P):
        exS += 1
        z = ev(P, Fr(1))
        if zmin is None or z < zmin[0]: zmin = (z, n)
        continue
    surv.append((n, float(ev(P, Fr(1))), line.split()[1:]))
print(f"[{lo},{hi}): tested {t}; BFF I excl {exI}; of the rest: BFF II best-forest would excl {exF}, "
      f"BFF-Shearer excl {exS}; survivors {len(surv)}")
if zmin: print("smallest positive Z among excluded:", float(zmin[0]), "at", zmin[1])
for s in surv[:40]: print("SURV", s[0], "Z(1)=%.5f" % s[1], " ".join(s[2]))
