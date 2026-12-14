"""Brief 145 (computed, exact): re-check a negative for the rank-1 single-coordinate CG family.
Usage: cglpcheck.py n phi h pool.npy
Every pool column is checked BAD exactly; the CG-strengthened LP (all rows sum_c x_c floor(c_k/t) <= floor(beta_k/t),
complete t-set) is solved over the pool, its primal rationalised and scaled to satisfy every row exactly; the exact
value is printed.  If it is >= y_h, NO certificate of the form F(v) = sum lam_kt floor(v_k/t) exists (LP duality:
any such F with F >= 1 on bad vectors has F(beta) >= sum_c x_c F(c) >= sum x).  This does NOT bound the integer
packing from below; it only rules out this certificate family."""
import sys, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from certF import Ctx
sys.path.insert(0, '../fibres-2-data')
from cgfast import read_opt
from cgcert import rows_for
n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); A = np.load(sys.argv[4])
C = Ctx(n, ch, h); beta = C.beta
P = [tuple(int(round(v)) for v in A[:, j]) for j in range(A.shape[1])]
P = [c for c in dict.fromkeys(P) if all(a <= b for a, b in zip(c, beta)) and not C.good_exact(c)]
print('pool columns exactly bad and <= beta:', len(P), 'of', A.shape[1], flush=True)
lab = rows_for(beta, P, 0)
M = np.array([[c[k] // t for c in P] for k, t in lab], float); r = np.array([beta[k] // t for k, t in lab], float)
lp = linprog(-np.ones(len(P)), A_ub=M, b_ub=r, bounds=(0, None), method='highs')
x = [max(Fr(float(v)).limit_denominator(10 ** 9), Fr(0)) for v in lp.x]
s = Fr(1)
for (k, t), rr in zip(lab, r):
    load = sum(xi * (c[k] // t) for xi, c in zip(x, P) if xi)
    if load > int(rr): s = min(s, Fr(int(rr)) / load)
V = s * sum(x)
print('exact feasible CG-LP value', float(V), 'y_h', C.yh,
      '=> NO rank-1 single-coordinate CG certificate' if V >= C.yh else '=> pool value below y_h (inconclusive)')
