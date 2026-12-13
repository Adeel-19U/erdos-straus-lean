"""Brief 127 route (a): what the fibre lemma needs at N0 = p*M vs the best certified lower bound on minU(M)
(BFF-Shearer, optimised rules: minU(M) >= prod y_i * Z). Needed (simple form): p*minU(M) > sigma(M).
Needed (middle-term form, any U with |U| = t): p*t > sum_{e|M} min(t, M/e)  [c_e(U) <= min(|U|, M/e)]."""
from fractions import Fraction as Fr
from general import search, ubar, alphas
from shearer_slab import fac_of, Zpoly, ev, positive_on_01
N0 = 218243025
def sigma(n):
    return sum(d for d in range(1, int(n**.5)+1) if n % d == 0 for d in {d, n//d})
def divisors(n):
    out = set()
    for d in range(1, int(n**.5)+1):
        if n % d == 0: out |= {d, n//d}
    return sorted(out)
for p in (19, 17, 13, 11, 7):
    M = N0 // p; fac = fac_of(M); s = sigma(M); D = divisors(M)
    need_simple = s // p + 1
    lo, hi = 0, M        # least t with p*t > sum min(t, M/e)
    while lo < hi:
        t = (lo + hi)//2
        if p*t > sum(min(t, M//e) for e in D): hi = t
        else: lo = t + 1
    R, _ = search(fac)
    u = ubar(fac, R, True); P = Zpoly(u, len(fac)); z = ev(P, Fr(1)); okr = z > 0 and positive_on_01(P)
    al = alphas(fac, R); Y = 1
    for i, (q, e) in enumerate(fac): Y *= q**e - al.get(frozenset([i]), 0)
    lb = Y * z if okr else None
    print(f"p={p} M={M}: need minU(M) >= {need_simple} (density {need_simple/M:.4f}); middle-term form needs >= {lo} "
          f"({lo/M:.4f}); certified lower bound {None if lb is None else int(lb)} "
          f"({'n/a' if lb is None else '%.4f' % (lb/M)}); shortfall factor {'n/a' if lb is None else '%.1f' % (lo/lb)}")
