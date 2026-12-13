"""Brief 138, exploration (float; a guide only). Hub-fibre model: fibre a of the hub h carries extra block counts
c_K (K = nonempty subset of the other primes; the original index set is K+h). The fibre is 'good' when the fibre
Theorem B holds: y_j - c_{j} > 0 and Z(lam*u) > 0 on [0,1]. Column generation for the fractional adversary:
can a distribution over bad fibres have mean <= cbar = alpha/y_h ?"""
import sys, itertools, numpy as np
from scipy.optimize import linprog
sys.path.insert(0, '.')
from thm import fac_of, read_opt, alphas

def setup(n, ch, h):
    fac = fac_of(n); al = alphas(fac, ch); N = len(fac)
    y = [p**s - al.get(1 << i, 0) for i, (p, s) in enumerate(fac)]
    oth = [i for i in range(N) if i != h]; m = len(oth)
    def tomask(K): return sum(1 << oth[k] for k in range(m) if K >> k & 1)
    Ks = list(range(1, 1 << m))                     # fibre index sets (bits over oth)
    base = np.array([al.get(tomask(K), 0) if bin(K).count('1') >= 2 else 0 for K in Ks], float)
    abig = np.array([al.get(tomask(K) | (1 << h), 0) for K in Ks], float)   # budgets alpha(K+h)
    yo = np.array([y[i] for i in oth], float)
    return dict(fac=fac, y=y, h=h, m=m, Ks=Ks, base=base, abig=abig, yo=yo, yh=y[h])

def families(m, Ks):
    big = [k for k, K in enumerate(Ks) if bin(K).count('1') >= 2]
    fam = {1: [(k,) for k in big]}
    for r in (2, 3):
        fam[r] = [t for t in itertools.combinations(big, r)
                  if all(Ks[a] & Ks[b] == 0 for a, b in itertools.combinations(t, 2))]
    return fam

def zcoef(S, c, fam):
    m = S['m']; Ks = S['Ks']
    yj = S['yo'] - np.array([c[(1 << j) - 1] for j in range(m)])
    if (yj <= 0).any(): return None
    u = np.zeros(len(Ks))
    for k, K in enumerate(Ks):
        if bin(K).count('1') >= 2:
            d = 1.0
            for j in range(m):
                if K >> j & 1: d *= yj[j]
            u[k] = (S['base'][k] + c[k]) / d
    e = [1.0]
    for r in (1, 2, 3):
        e.append(sum(np.prod([u[k] for k in t]) for t in fam[r]) if fam[r] else 0.0)
    return [1.0, -e[1], e[2], -e[3]], yj

def minZ(P):
    lam = np.linspace(0, 1, 401)
    v = P[0] + P[1]*lam + P[2]*lam**2 + P[3]*lam**3
    return v.min()

def good(S, c, fam):
    r = zcoef(S, c, fam)
    return r is not None and minZ(r[0]) > 0

def thresh(S, d, fam, hi=1e6):
    """largest t with t*d good (bisection; goodness is down-closed)."""
    lo = 0.0
    if not good(S, 0*d, fam): return 0.0
    h = 1.0
    while good(S, h*d, fam) and h < hi: lo = h; h *= 2
    for _ in range(50):
        mid = (lo + h) / 2
        if good(S, mid*d, fam): lo = mid
        else: h = mid
    return h

if __name__ == '__main__':
    n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3])
    S = setup(n, ch, h); fam = families(S['m'], S['Ks'])
    cbar = S['abig'] / S['yh']
    print('yh', S['yh'], 'spread good?', good(S, cbar, fam), 'thresh along cbar', thresh(S, cbar, fam))
    P, yj = zcoef(S, cbar, fam); print('spread Z(1)', sum(P), 'y', yj)
