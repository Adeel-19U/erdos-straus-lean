"""Brief 130: exact (Fraction) evaluation of Theorem B (general enlargement) and Theorem C (grouped coordinates).
choice: dict exponent-tuple e (divisor d>1 of N) -> mask T (nonempty subset of supp e); missing = identity.
groups: list of masks partitioning [n] (singletons = Theorem B).  Returns (Zpoly coefficients over the group
index sets, details).  Certification: every y_i > 0, each in-group zeta_G polynomial and the final polynomial
positive on [0,1] (Bernstein coefficients > 0 after degree elevation, else Sturm)."""
import itertools, sys
from fractions import Fraction as Fr
from functools import lru_cache

def divisors(fac):
    for e in itertools.product(*[range(s+1) for _, s in fac]):
        if any(e): yield e

def supp(e): return sum(1 << i for i, x in enumerate(e) if x)

def alphas(fac, choice):
    al = {}
    for e in divisors(fac):
        T = choice.get(e, supp(e))
        assert T and (T & ~supp(e)) == 0, (e, T)
        b = 1
        for i, (p, s) in enumerate(fac):
            if T >> i & 1: b *= p**(s - e[i])
        al[T] = al.get(T, 0) + b
    return al

def zpoly(u, r):
    """independence polynomial sum over families of disjoint masks K (|K|>=2, u[K] given) of prod(-lam u_K)."""
    @lru_cache(None)
    def Z(S):
        if bin(S).count('1') < 2: return (Fr(1),)
        lo = S & -S; rest = S ^ lo
        acc = list(Z(rest))
        J = rest
        while J:
            K = J | lo
            if K in u and u[K]:
                sub = Z(S ^ K)
                if len(sub) + 1 > len(acc): acc += [Fr(0)] * (len(sub) + 1 - len(acc))
                for d, c in enumerate(sub): acc[d+1] -= u[K] * c
            J = (J - 1) & rest
        return tuple(acc)
    return list(Z((1 << r) - 1))

def ev(P, t): return sum(c * t**d for d, c in enumerate(P))

def bernstein_pos(P, maxelev=60):
    """True if the polynomial is > 0 on [0,1], certified by positive Bernstein coefficients (some elevation)."""
    from math import comb
    k = len(P) - 1
    if k <= 0: return P[0] > 0
    b = [sum(Fr(comb(j, i), comb(k, i)) * P[i] for i in range(j+1)) for j in range(k+1)]
    for _ in range(maxelev + 1):
        if all(x > 0 for x in b): return True
        m = len(b) - 1
        b = [b[0]] + [Fr(j, m+1) * b[j-1] + Fr(m+1-j, m+1) * b[j] for j in range(1, m+1)] + [b[m]]
    return False

def theorem(fac, choice, groups=None):
    n = len(fac)
    if groups is None: groups = [1 << i for i in range(n)]
    al = alphas(fac, choice)
    y = [p**s - al.get(1 << i, 0) for i, (p, s) in enumerate(fac)]
    if min(y) <= 0: return None
    def ub(I):
        d = 1
        for i in range(n):
            if I >> i & 1: d *= y[i]
        return Fr(al.get(I, 0), d)
    zeta = []; ok = True
    for G in groups:
        idx = [i for i in range(n) if G >> i & 1]
        u = {}
        for k in range(2, len(idx)+1):
            for c in itertools.combinations(range(len(idx)), k):
                I = sum(1 << idx[j] for j in c); u[sum(1 << j for j in c)] = ub(I)
        Pg = zpoly(u, len(idx)) if len(idx) >= 2 else [Fr(1)]
        if not bernstein_pos(Pg): ok = False
        zeta.append(ev(Pg, Fr(1)))
    r = len(groups); W = {}
    for I in range(1, 1 << n):
        if bin(I).count('1') < 2: continue
        K = sum(1 << g for g, G in enumerate(groups) if G & I)
        if bin(K).count('1') < 2: continue
        v = ub(I)
        for g in range(r):
            if K >> g & 1: v /= zeta[g]
        W[K] = W.get(K, 0) + v
    P = zpoly(W, r)
    return P, ok and bernstein_pos(P), y, zeta

def fac_of(n):
    f = []; p = 3
    while n > 1:
        if n % p == 0:
            s = 0
            while n % p == 0: n //= p; s += 1
            f.append((p, s))
        p += 2
    return f

def read_opt(fn):
    ch = {}
    for line in open(fn):
        t = line.split()
        if t and t[0] == 'D': ch[tuple(map(int, t[1:-2]))] = int(t[-1])
    return ch

if __name__ == '__main__':
    n = int(sys.argv[1]); fac = fac_of(n)
    ch = read_opt(sys.argv[2]) if len(sys.argv) > 2 else {}
    P, ok, y, z = theorem(fac, ch)
    print(n, fac, 'Z(1) =', ev(P, Fr(1)), float(ev(P, Fr(1))), 'certified' if ok else 'NOT certified', 'y', y)
