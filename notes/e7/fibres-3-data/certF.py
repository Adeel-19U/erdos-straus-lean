"""Brief 145: Theorem F' certificates (Chvatal-Gomory / superadditive form) and their exact checker.
A certificate is a list of terms (mu, u, t): mu >= 0 rational, u a nonnegative integer vector over the fibre
coordinates (dict index -> int), t a positive integer.  F(v) = sum mu * floor(u.v / t) is monotone and superadditive.
Theorem F'' (fibres-3.md §2): if F(c) >= 1 for every bad integer c <= beta and F(beta) < y_h, no covering.
check(): exact.  (1) F(beta) < y_h in Fractions.  (2) box branch-and-bound over [0, beta]: a box [lo, hi] is closed if
F(lo) >= 1 (then F >= 1 on the box, F monotone) or hi is GOOD (then the box is good, Lemma F1); goodness of every
closing corner is decided EXACTLY (thmF.Fibre.good: Fractions + Bernstein/Sturm).  A point box that is bad with
F < 1 is a counterexample (returned; used as exact pricing).  Float g is only used to order work, never to close."""
import sys, time, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, '../fibres-2-data'); sys.path.insert(0, '../fibres-data')
from thmF import Fibre
from thm import fac_of, read_opt
from cgfast import setup, Eval
from exactcheck import phi_dict

class Ctx:
    def __init__(s, n, ch, h):
        s.E = Eval(n, ch, h); fac = fac_of(n)
        s.F = Fibre(n, fac, phi_dict(n, fac, ch), h)
        _, y, oth, m, Ks, base, beta = setup(n, ch, h)
        s.pos = [s.F.Ks.index(frozenset(oth[j] for j in range(m) if K >> j & 1)) for K in Ks]
        assert list(s.F.y) == list(y) and all(s.F.beta[s.pos[k]] == beta[k] for k in range(len(Ks)))
        s.beta = [int(b) for b in beta]; s.yh = y[h]; s.D = len(Ks); s.Ks = Ks; s.oth = oth; s.fac = fac
    def good_exact(s, c):
        v = [0] * s.D
        for k in range(s.D): v[s.pos[k]] = int(c[k])
        return s.F.good(tuple(v))

def Fval(terms, v):
    return sum((mu * ((sum(a * v[k] for k, a in u.items())) // t) for mu, u, t in terms), Fr(0))

def check(C, terms, maxboxes=10**6, stop_at_first=True, TL=1e9):
    """returns (ok, Fbeta, counterexamples, stats)"""
    Fb = Fval(terms, C.beta)
    D = C.D; cex = []; nb = 0; nex = 0; t0 = time.time()
    stack = [([0] * D, list(C.beta))]
    while stack:
        lo, hi = stack.pop(); nb += 1
        if nb > maxboxes or time.time() - t0 > TL: return None, Fb, cex, dict(boxes=nb, exact=nex, reason='budget')
        if Fval(terms, lo) >= 1: continue
        if C.E.g(np.array(hi, float)) > 1e-9:          # float says good: confirm exactly
            nex += 1
            if C.good_exact(hi): continue
        if lo == hi:                                     # bad point with F < 1
            if not C.good_exact(lo):
                cex.append(tuple(lo))
                if stop_at_first: return False, Fb, cex, dict(boxes=nb, exact=nex)
            continue
        # split the coordinate with the largest weighted range
        best = None
        for k in range(D):
            if hi[k] > lo[k]:
                sc = (hi[k] - lo[k]) / (C.beta[k] + 1)
                if best is None or sc > best[0]: best = (sc, k)
        k = best[1]; mid = (lo[k] + hi[k]) // 2
        a_hi = hi[:]; a_hi[k] = mid; b_lo = lo[:]; b_lo[k] = mid + 1
        stack.append((lo, a_hi)); stack.append((b_lo, hi))
    ok = (not cex) and Fb < C.yh
    return ok, Fb, cex, dict(boxes=nb, exact=nex)
