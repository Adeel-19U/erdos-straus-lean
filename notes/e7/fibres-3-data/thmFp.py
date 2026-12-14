"""Brief 145: EXACT Theorem F'' certificate (rank-1 single-coordinate Chvatal-Gomory form) for small N, from the
COMPLETE list of minimal bad fibre vectors (thmF.minimal_bad, exact).  Used by harnessFp.py (soundness on 421 N).
F(v) = sum_{k,t} lam_kt floor(v_k / t), lam >= 0 rational.  Accept iff  min over minimal bad c of F(c) >= 1  and
F(beta) < y_h  (both exact).  By monotonicity of F and up-closure of bad (Lemma F1), F >= 1 on every bad c <= beta."""
import sys
sys.path.insert(0, '../fibres-2-data'); sys.path.insert(0, '../thmB-audit-data')
from thmF import Fibre, minimal_bad
from fractions import Fraction as Fr
import numpy as np
from scipy.optimize import linprog
def tset(b): return sorted({b // (q + 1) + 1 for q in range(1, b + 1)})
def certify_Fp(N, fac, phi, h, cap=300000):
    F = Fibre(N, fac, phi, h)
    if min(F.y) <= 0: return False, dict(reason='y<=0')
    yh = F.y[h]; beta = F.beta
    bad = minimal_bad(F, cap)
    if bad is None: return False, dict(reason='box too large')
    if not bad: return True, dict(reason='no bad fibre', Fb=0)
    if any(not any(c) for c in bad): return False, dict(reason='zero fibre bad')
    lab = [(k, t) for k, b in enumerate(beta) if b > 0 for t in tset(b)]
    A = np.array(bad, float).T
    M = np.array([np.floor(A[k] / t) for k, t in lab]); r = np.array([beta[k] // t for k, t in lab], float)
    lp = linprog(-np.ones(A.shape[1]), A_ub=M, b_ub=r, bounds=(0, None), method='highs')
    if lp.status != 0: return False, dict(reason='LP status %d' % lp.status)
    V = -lp.fun
    if V >= yh - 1e-9: return False, dict(V=V, reason='CG-LP >= y_h')
    lam = [max(Fr(float(x)).limit_denominator(10 ** 7), Fr(0)) for x in -lp.ineqlin.marginals]
    terms = [(l, k, t) for l, (k, t) in zip(lam, lab) if l > 0]
    Fv = lambda c: sum((l * (c[k] // t) for l, k, t in terms), Fr(0))
    mn = min(Fv(c) for c in bad)
    if mn <= 0: return False, dict(V=V, reason='rational lam failed')
    Fb = Fv(beta) / mn
    return Fb < yh, dict(V=V, Fb=Fb, nbad=len(bad), reason='certified' if Fb < yh else 'F(beta)>=y_h')
