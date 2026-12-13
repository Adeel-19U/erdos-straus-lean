"""Brief 127: BFF slab removal + Shearer on the slab complement S (route b, 'BFF-Shearer').
x uniform on the product set S; A_I = {x_I in C_I} (|I|>=2) depends only on coordinates I, so the graph
'I ~ J iff I∩J ≠ ∅' is a dependency graph (mutual independence from non-neighbours). P(A_I) = u_I <= ubar_I.
Shearer: if Z(t*ubar) > 0 for t in [0,1] then P(no A_I) >= Z(ubar) > 0, contradicting a covering.
Z(lam) = sum over families of pairwise disjoint I ⊆ [n], |I| >= 2, of prod (-lam*ubar_I).  Exact (Fractions).
mode 'II': BFF II enlargement at prime index 1 (fac[0]); mode 'I': no enlargement (BFF I widths)."""
import sys
from fractions import Fraction as Fr
from itertools import combinations
sys.path.insert(0, '../bff-data')
from bffcheck import data, u_of, psi

def weights(fac, mode='II'):
    n = len(fac)
    if mode == 'II':
        w, z = data(fac)
        return {frozenset(I): u_of(I, w, z) for k in range(2, n+1) for I in combinations(range(1, n+1), k)}
    x = {}
    for i, (p, s) in enumerate(fac, start=1):
        a = (p**s - 1)//(p - 1); x[i] = Fr(a, p**s - a)
    out = {}
    for k in range(2, n+1):
        for I in combinations(range(1, n+1), k):
            r = Fr(1)
            for i in I: r *= x[i]
            out[frozenset(I)] = r
    return out

def Zpoly(u, n):
    """Z as a polynomial in lam: list of Fraction coefficients. Recursion on the least element of S."""
    from functools import lru_cache
    @lru_cache(None)
    def Z(S):
        if len(S) < 2: return (Fr(1),)
        m = min(S); rest = S - {m}
        acc = list(Z(rest))
        for k in range(1, len(rest)+1):
            for J in combinations(sorted(rest), k):
                I = frozenset((m,) + J)
                sub = Z(S - I)
                coef = [Fr(0)] + [-u[I]*c for c in sub]
                if len(coef) > len(acc): acc += [Fr(0)]*(len(coef)-len(acc))
                for d, c in enumerate(coef): acc[d] += c
        return tuple(acc)
    return list(Z(frozenset(range(1, n+1))))

def ev(P, t): return sum(c * t**d for d, c in enumerate(P))

def positive_on_01(P):
    import sympy
    lam = sympy.symbols('lam')
    poly = sympy.Poly(sum(sympy.Rational(c.numerator, c.denominator)*lam**d for d, c in enumerate(P)), lam)
    return poly.count_roots(0, 1) == 0 and ev(P, Fr(1)) > 0

def test(fac, mode='II'):
    u = weights(fac, mode); P = Zpoly(u, len(fac))
    return ev(P, Fr(1)), positive_on_01(P)

def fac_of(n):
    f = []; p = 3
    while n > 1:
        if n % p == 0:
            s = 0
            while n % p == 0: n //= p; s += 1
            f.append((p, s))
        p += 2
    return f

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        fac = fac_of(n)
        for mode in ('II', 'I'):
            labs = [fac] if mode == 'I' else [[fac[k]] + fac[:k] + fac[k+1:] for k in range(len(fac))]
            for L in labs:
                Z1, ok = test(L, mode)
                print(n, mode, 'p1=%d' % L[0][0], 'Z(1)=%.6f' % float(Z1), 'region' if ok else 'NOT in region')
