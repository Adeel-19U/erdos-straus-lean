"""Independent check of Z for the BFF-Shearer test: enumerate all families of pairwise disjoint subsets of [n]
(each of size >= 2) by bitmask DFS, ubar_I recomputed from scratch from the formulas in beyond-bff.md §2
(not via bffcheck.py). Exact Fractions; plus a float grid scan of lambda in [0,1]."""
import sys
from fractions import Fraction as Fr

def ubar_table(fac):
    n = len(fac); (p1, s1) = fac[0]
    A = [(p**s - 1)//(p - 1) for p, s in fac]
    y = [p1**s1 - A[0]] + [p**s - 2*A[i] for i, (p, s) in enumerate(fac) if i > 0]
    A1b = (p1**(s1-1) - 1)//(p1 - 1)
    u = {}
    for mask in range(1, 1 << n):
        idx = [i for i in range(n) if mask >> i & 1]
        if len(idx) < 2: continue
        alpha = 1
        for i in idx: alpha *= A[i]
        if 0 in idx and len(idx) == 2: alpha = A1b * A[idx[1]]
        den = 1
        for i in idx: den *= y[i]
        u[mask] = Fr(alpha, den)
    return u, y

def families(n, u):
    """coefficients c_k = sum over families of k pairwise disjoint sets of prod u_I (Z(lam) = sum (-lam)^k c_k)."""
    masks = sorted(u)
    coeff = {}
    def dfs(start, used, k, prod):
        coeff[k] = coeff.get(k, 0) + prod
        for j in range(start, len(masks)):
            m = masks[j]
            if m & used: continue
            dfs(j + 1, used | m, k + 1, prod * u[m])
    dfs(0, 0, 0, Fr(1))
    return [(-1)**k * coeff[k] for k in sorted(coeff)]

if __name__ == '__main__':
    fac = [(3,3),(5,2),(7,1),(11,1),(13,1),(17,1),(19,1)]
    if len(sys.argv) > 1: fac = [tuple(map(int, t.split('^'))) for t in sys.argv[1:]]
    u, y = ubar_table(fac)
    P = families(len(fac), u)
    Z1 = sum(P)
    print('y =', y, ' coefficients (lam^k):', [float(c) for c in P])
    print('Z(1) =', Z1, '=', float(Z1))
    m = min(sum(float(c) * (t/10000)**k for k, c in enumerate(P)) for t in range(10001))
    print('min over grid of Z(lam), lam in [0,1]:', m)
