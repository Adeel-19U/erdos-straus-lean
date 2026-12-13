"""Brief 130, heuristic only: hub-fibre conditioning in the optimistic 'spread' scenario (blocks through the hub
spread evenly over the y_h hub values). If even this does not give Z > 0, the fibre route cannot help."""
import sys
from fractions import Fraction as Fr
from thm import *
def fibre_spread(fac, ch, h):
    al = alphas(fac, ch); n = len(fac)
    y = [p**s - al.get(1 << i, 0) for i, (p, s) in enumerate(fac)]
    idx = [i for i in range(n) if i != h]; m = len(idx)
    al2 = {}
    for X, c in al.items():
        if X >> h & 1:
            J = X ^ (1 << h)
            if not J: continue
            c = Fr(c, y[h])
        else: J = X
        K = sum(1 << k for k, i in enumerate(idx) if J >> i & 1)
        al2[K] = al2.get(K, 0) + c
    y2 = [fac[i][0]**fac[i][1] - al2.get(1 << k, 0) for k, i in enumerate(idx)]
    if min(y2) <= 0: return None
    u = {}
    for K, c in al2.items():
        if bin(K).count('1') >= 2:
            d = 1
            for k in range(m):
                if K >> k & 1: d *= y2[k]
            u[K] = c / d
    P = zpoly(u, m); return float(ev(P, Fr(1))), y2
if __name__ == '__main__':
    n = int(sys.argv[1]); fac = fac_of(n); ch = read_opt(sys.argv[2])
    P, ok, y, z = theorem(fac, ch); print('Theorem B Z(1)', float(ev(P, Fr(1))))
    for h in range(len(fac)): print('hub', fac[h], fibre_spread(fac, ch, h))
