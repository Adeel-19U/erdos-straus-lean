"""Brief 127: BFF-Shearer with partial enlargement. Hub prime index 0 (p1 = 3). For i in T the moduli p1*p_i^k
are enlarged to p_i^k (slabs doubled at i, pair {1,i} loses k1 = 1); for i not in T nothing changes.
alpha({i}) = (2 if i in T else 1) A_i; alpha({1,i}) = (A1b if i in T else A1) A_i; alpha(I) = prod A otherwise.
ubar_I = alpha(I)/prod y_i, y_i = p^s - alpha({i}). Exact. Prints the best T (max Z(1) with region OK)."""
import sys
from fractions import Fraction as Fr
from itertools import combinations
from shearer_slab import Zpoly, ev, positive_on_01, fac_of

def weights_T(fac, T):
    n = len(fac); A = [(p**s - 1)//(p - 1) for p, s in fac]
    p1, s1 = fac[0]; A1b = (p1**(s1-1) - 1)//(p1 - 1)
    y = [p**s - (2*A[i] if i in T else A[i]) for i, (p, s) in enumerate(fac)]
    assert min(y) > 0
    u = {}
    for k in range(2, n+1):
        for I in combinations(range(n), k):
            if len(I) == 2 and I[0] == 0:
                al = (A1b if I[1] in T else A[0]) * A[I[1]]
            else:
                al = 1
                for i in I: al *= A[i]
            den = 1
            for i in I: den *= y[i]
            u[frozenset(i+1 for i in I)] = Fr(al, den)
    return u

def best(n):
    fac = fac_of(n); m = len(fac); res = []
    for r in range(m):
        for T in combinations(range(1, m), r):
            P = Zpoly(weights_T(fac, set(T)), m)
            z = ev(P, Fr(1))
            res.append((z, T, z > 0 and positive_on_01(P)))
    res.sort(key=lambda t: -t[0])
    return fac, res

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        fac, res = best(n)
        full = [r for r in res if r[1] == tuple(range(1, len(fac)))][0]
        print(n, fac, 'full T: Z=%.5f' % float(full[0]), '| best T', [fac[i][0] for i in res[0][1]],
              'Z=%.5f' % float(res[0][0]), 'region' if res[0][2] else '')
