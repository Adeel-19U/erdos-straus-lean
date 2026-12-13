"""Brief 143: exact re-check of a column-generation pool (computed, exact arithmetic).
Usage: exactcheck.py n phi_file h pool.npy
1. phi (Brief 130 mask format) -> an explicit map m -> phi(m) on all divisors; alpha recomputed by thmB.alphas
   (Brief 132's independent code) and compared with the float setup.
2. every pool vector is checked BAD exactly (thmF.Fibre.good: Fractions + Bernstein/Sturm).
3. the LP over the pool is re-solved, its primal x rationalised and scaled to satisfy sum x_c c <= beta exactly;
   the exact value sum x is printed.  If it is >= y_h, no w as in Theorem F exists (LP duality, fibres.md §2 Rem. 1,3)."""
import sys, numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, '.'); sys.path.insert(0, '../fibres-data')
from thmF import Fibre
from thm import fac_of, read_opt
from cgfast import setup
from scipy.optimize import linprog
def phi_dict(n, fac, ch):
    import itertools
    out = {}
    for e in itertools.product(*[range(s + 1) for _, s in fac]):
        if not any(e): continue
        m = 1
        for (p, _), x in zip(fac, e): m *= p ** x
        T = ch.get(e, sum(1 << i for i, x in enumerate(e) if x))
        pm = 1
        for i, ((p, _), x) in enumerate(zip(fac, e)):
            if T >> i & 1: pm *= p ** x
        out[m] = pm
    return out
if __name__ == '__main__':
    n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); A = np.load(sys.argv[4])
    fac = fac_of(n); F = Fibre(n, fac, phi_dict(n, fac, ch), h)
    _, y, oth, m, Ks, base, beta = setup(n, ch, h)
    # bit-mask K over oth  ->  index in F.Ks
    pos = {K: F.Ks.index(frozenset(oth[j] for j in range(m) if K >> j & 1)) for K in Ks}
    assert list(F.y) == list(y), (F.y, y)
    assert all(F.beta[pos[K]] == beta[k] for k, K in enumerate(Ks)), 'beta mismatch'
    cols = []
    for j in range(A.shape[1]):
        c = [0] * len(F.Ks)
        for k, K in enumerate(Ks): c[pos[K]] = int(round(A[k, j]))
        cols.append(c)
    ok = [not F.good(tuple(c)) and all(ci <= bi for ci, bi in zip(c, F.beta)) for c in cols]
    print('pool', len(cols), 'exactly bad and <= beta:', sum(ok), flush=True)
    cols = [c for c, o in zip(cols, ok) if o]
    M = np.array(cols, float).T; b = np.array(F.beta, float)
    lp = linprog(-np.ones(M.shape[1]), A_ub=M, b_ub=b, bounds=(0, None), method='highs')
    x = [max(Fr(float(v)).limit_denominator(10 ** 9), Fr(0)) for v in lp.x]
    load = [sum(x[j] * cols[j][k] for j in range(len(cols))) for k in range(len(F.beta))]
    s = min([Fr(1)] + [Fr(F.beta[k]) / load[k] for k in range(len(load)) if load[k] > F.beta[k]])
    V = s * sum(x)
    print('exact feasible LP value', float(V), '=', V if V.denominator < 10**6 else '(rational)', 'y_h', F.y[h],
          'NO certificate possible (V >= y_h)' if V >= F.y[h] else 'pool value below y_h (inconclusive)')
