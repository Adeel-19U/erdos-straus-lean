"""Brief 143: EXACT (Fraction) check of Theorem F (fibres.md §2) for an arbitrary enlargement phi and hub h.
Independent of fibres-data/; uses only thmB-audit-data/thmB.py (Brief 132's independent Theorem B code) for
factor/divisors/alphas/zpoly/positive_on_01.
  good(c): Theorem B' holds for the fibre data  b_J = alpha(J)[|J|>=2] + c_J,  |X_j| = p_j^s_j  (j != h)
           i.e. y'_j = p_j^s_j - alpha({j}) - c_{j} > 0 for all j and Z(lam*u) > 0 on [0,1]   (exact: Sturm)
  Theorem F certifies 'no covering' iff all y_i > 0 and some w >= 0 has w.c >= 1 for every bad integer c <= beta
  and w.beta < y_h.  Bad is up-closed (Lemma F1), so it suffices that w.c >= 1 on the MINIMAL bad c <= beta.
certify(): enumerates all minimal bad c <= beta exactly (threshold on the last coordinate by bisection), solves the
LP with HiGHS, rationalises the dual w and re-verifies (a) and (b) in exact arithmetic. Returns (claim, info)."""
import sys, itertools
from fractions import Fraction as Fr
from functools import lru_cache
sys.path.insert(0, '../thmB-audit-data')
from thmB import factor, divisors, alphas, zpoly, positive_on_01, ev
import numpy as np
from scipy.optimize import linprog

def bern_pos(P, maxelev=40):
    from math import comb
    k = len(P) - 1
    if k <= 0: return P[0] > 0
    b = [sum(Fr(comb(j, i), comb(k, i)) * P[i] for i in range(j + 1)) for j in range(k + 1)]
    for _ in range(maxelev):
        if all(x > 0 for x in b): return True
        if b[0] <= 0 or b[-1] <= 0: return False
        m = len(b) - 1
        b = [b[0]] + [Fr(j, m + 1) * b[j - 1] + Fr(m + 1 - j, m + 1) * b[j] for j in range(1, m + 1)] + [b[m]]
    return None                                   # undecided -> Sturm

def pos01(P):
    r = bern_pos(P)
    return positive_on_01(P) if r is None else r

class Fibre:
    def __init__(self, N, fac, phi, h):
        self.fac = fac; self.h = h; n = len(fac)
        self.al = alphas(N, fac, phi)
        self.y = [p ** s - self.al.get(frozenset([i]), 0) for i, (p, s) in enumerate(fac)]
        self.O = [i for i in range(n) if i != h]
        self.Ks = [frozenset(K) for r in range(1, len(self.O) + 1) for K in itertools.combinations(self.O, r)]
        self.beta = [self.al.get(K | {h}, 0) for K in self.Ks]
        self.idx = [k for k, b in enumerate(self.beta) if b > 0]       # coordinates that can be nonzero
        self.cache = {}
    def good(self, c):                             # c: tuple over self.Ks
        key = tuple(c)
        if key in self.cache: return self.cache[key]
        fac, al = self.fac, self.al
        cd = dict(zip(self.Ks, c))
        yj = {j: fac[j][0] ** fac[j][1] - al.get(frozenset([j]), 0) - cd.get(frozenset([j]), 0) for j in self.O}
        if any(v <= 0 for v in yj.values()): r = False
        else:
            u = {}
            for K in self.Ks:
                if len(K) >= 2:
                    b = al.get(K, 0) + cd[K]
                    if b:
                        d = 1
                        for j in K: d *= yj[j]
                        u[K] = Fr(b, d)
            r = pos01(zpoly(u)) if u else True
        self.cache[key] = r; return r

def minimal_bad(F, cap=300000):
    """all minimal bad c <= beta (exact).  Returns list of tuples, or None if the box is too large."""
    D = len(F.Ks); idx = F.idx
    if not idx: return [] if F.good(tuple([0] * D)) else [tuple([0] * D)]   # beta = 0: only c = 0 (Brief 143 fix)
    box = 1
    for k in idx: box *= F.beta[k] + 1
    if box > cap * (F.beta[idx[-1]] + 1): return None
    last = idx[-1]; pre = idx[:-1]
    INF = F.beta[last] + 1
    @lru_cache(None)
    def thr(cp):                                 # least value of the last coordinate making the vector bad
        c = [0] * D
        for k, v in zip(pre, cp): c[k] = v
        c[last] = F.beta[last]
        if F.good(tuple(c)): return INF
        lo, hi = 0, F.beta[last]
        while lo < hi:
            mid = (lo + hi) // 2; c[last] = mid
            if F.good(tuple(c)): lo = mid + 1
            else: hi = mid
        return lo
    out = []
    for cp in itertools.product(*[range(F.beta[k] + 1) for k in pre]):
        t = thr(cp)
        if t == INF: continue
        if t > 0 and t != INF:
            pass
        mini = True
        for a, k in enumerate(pre):
            if cp[a] > 0:
                cq = cp[:a] + (cp[a] - 1,) + cp[a + 1:]
                if thr(cq) <= t: mini = False; break
        if mini:
            c = [0] * D
            for k, v in zip(pre, cp): c[k] = v
            c[last] = t; out.append(tuple(c))
    return out

def certify(N, fac, phi, h, cap=300000):
    F = Fibre(N, fac, phi, h)
    if min(F.y) <= 0: return False, dict(reason='y<=0')
    yh = F.y[h]; beta = F.beta
    bad = minimal_bad(F, cap)
    if bad is None: return False, dict(reason='box too large')
    if not bad: return True, dict(V=0, nbad=0, w='0', reason='no bad fibre')
    if any(not any(c) for c in bad): return False, dict(V=float('inf'), nbad=len(bad), reason='zero fibre bad')
    A = np.array(bad, float).T
    lp = linprog(-np.ones(A.shape[1]), A_ub=A, b_ub=np.array(beta, float), bounds=(0, None), method='highs')
    if lp.status != 0: return False, dict(V=float('inf'), reason='LP status %d' % lp.status)
    V = -lp.fun
    if V >= yh - 1e-9: return False, dict(V=V, nbad=len(bad), reason='LP>=y_h')
    w = [max(Fr(float(x)).limit_denominator(10 ** 7), Fr(0)) for x in -lp.ineqlin.marginals]
    m = min(sum(wi * ci for wi, ci in zip(w, c)) for c in bad)
    if m <= 0: return False, dict(V=V, reason='rational w failed')
    w = [wi / m for wi in w]
    wb = sum(wi * bi for wi, bi in zip(w, beta))
    assert all(sum(wi * ci for wi, ci in zip(w, c)) >= 1 for c in bad)
    return (wb < yh), dict(V=V, wbeta=wb, nbad=len(bad), reason='certified' if wb < yh else 'w.beta>=y_h')
