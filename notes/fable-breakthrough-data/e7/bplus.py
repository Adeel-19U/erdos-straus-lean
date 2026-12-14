"""Exact (Fraction) evaluation of Theorem B and Theorem B+ (non-uniform slab measure).

fac    : list of (p, s)
choice : dict exponent-tuple e (divisor d>1 of N) -> mask T (nonempty subset of supp e); missing = identity
theta  : list of Fractions in [0,1], one per prime.  theta_i = 0 : uniform measure on S_i (Theorem B);
         theta_i = 1 : balanced ("harmonic") measure on the slab-pruned p_i-adic tree; in between: the mixture.

For each coordinate i let n_t = number of slab balls of depth t (classes whose enlarged modulus is p_i^t).
  uniform  : mU(t) = p^(s-t) / y,  y = p^s - sum_t n_t p^(s-t)        (needs y > 0)
  balanced : mH(t) = prod_{j<=t} 1/c_j,  c_j = max(1, p - n_j - floor(D_j)),  D_j = sum_{l>j} n_l p^(j-l)
  m(t)     = (1-theta) mU(t) + theta mH(t)
A block (enlarged class) with kept set T and exponents e has weight prod_{i in T} m_i(e_i);
u_I = sum of the weights of the blocks with kept set I (|I| >= 2);  Z = independence polynomial of the
intersection graph of index sets at -lambda*u.
"""
import itertools
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb


def divisors(fac):
    for e in itertools.product(*[range(s + 1) for _, s in fac]):
        if any(e):
            yield e


def supp(e):
    return sum(1 << i for i, x in enumerate(e) if x)


def slab_counts(fac, choice):
    n = [[0] * (s + 1) for _, s in fac]
    for e in divisors(fac):
        T = choice.get(e, supp(e))
        assert T and (T & ~supp(e)) == 0, (e, T)
        if T & (T - 1) == 0:
            i = T.bit_length() - 1
            n[i][e[i]] += 1
    return n


def coord_weights(p, s, n, theta):
    """returns (m[0..s], y, c[1..s]) ; None if y <= 0"""
    y = p ** s - sum(n[t] * p ** (s - t) for t in range(1, s + 1))
    if y <= 0:
        return None
    mU = [None] + [Fr(p ** (s - t), y) for t in range(1, s + 1)]
    mH = [None]
    c = [None]
    acc = Fr(1)
    for t in range(1, s + 1):
        D = sum(Fr(n[l], p ** (l - t)) for l in range(t + 1, s + 1))
        ct = max(1, p - n[t] - (D.numerator // D.denominator))
        c.append(ct)
        acc = acc / ct
        mH.append(acc)
    m = [None] + [(1 - theta) * mU[t] + theta * mH[t] for t in range(1, s + 1)]
    return m, y, c


def weights(fac, choice, theta):
    n = slab_counts(fac, choice)
    W = []
    for i, (p, s) in enumerate(fac):
        r = coord_weights(p, s, n[i], Fr(theta[i]))
        if r is None:
            return None
        W.append(r)
    return W, n


def ubar(fac, choice, theta):
    r = weights(fac, choice, theta)
    if r is None:
        return None
    W, n = r
    u = {}
    for e in divisors(fac):
        T = choice.get(e, supp(e))
        if T & (T - 1) == 0:
            continue
        w = Fr(1)
        for i in range(len(fac)):
            if T >> i & 1:
                w *= W[i][0][e[i]]
        u[T] = u.get(T, 0) + w
    return u, W, n


def zpoly(u, r):
    @lru_cache(None)
    def Z(S):
        if bin(S).count('1') < 2:
            return (Fr(1),)
        lo = S & -S
        rest = S ^ lo
        acc = list(Z(rest))
        J = rest
        while J:
            K = J | lo
            if K in u and u[K]:
                sub = Z(S ^ K)
                if len(sub) + 1 > len(acc):
                    acc += [Fr(0)] * (len(sub) + 1 - len(acc))
                for d, cf in enumerate(sub):
                    acc[d + 1] -= u[K] * cf
            J = (J - 1) & rest
        return tuple(acc)
    return list(Z((1 << r) - 1))


def ev(P, t):
    return sum(cf * t ** d for d, cf in enumerate(P))


def bernstein_pos(P, maxelev=200):
    k = len(P) - 1
    if k <= 0:
        return P[0] > 0
    b = [sum(Fr(comb(j, i), comb(k, i)) * P[i] for i in range(j + 1)) for j in range(k + 1)]
    for _ in range(maxelev + 1):
        if all(x > 0 for x in b):
            return True
        m = len(b) - 1
        b = [b[0]] + [Fr(j, m + 1) * b[j - 1] + Fr(m + 1 - j, m + 1) * b[j] for j in range(1, m + 1)] + [b[m]]
    return False


def sturm_pos(P):
    """exact: P > 0 on [0,1] (no root in [0,1] and P(0) > 0), via sympy root counting"""
    import sympy as sp
    x = sp.symbols('x')
    poly = sp.Poly(sum(sp.Rational(c.numerator, c.denominator) * x ** d for d, c in enumerate(P)), x)
    if poly.degree() <= 0:
        return P[0] > 0
    return P[0] > 0 and poly.count_roots(0, 1) == 0


def theorem(fac, choice, theta=None):
    k = len(fac)
    if theta is None:
        theta = [0] * k
    r = ubar(fac, choice, theta)
    if r is None:
        return None
    u, W, n = r
    P = zpoly(u, k)
    return dict(P=P, Z1=ev(P, Fr(1)), u=u, W=W, n=n)


def read_cert(path, k):
    ch = {}
    for line in open(path):
        w = line.split()
        if not w or w[0] != 'D':
            continue
        e = tuple(int(x) for x in w[1:1 + k])
        ch[e] = int(w[k + 2])
    return ch


def factor(n):
    f = []
    p = 3
    while p * p <= n:
        if n % p == 0:
            s = 0
            while n % p == 0:
                n //= p
                s += 1
            f.append((p, s))
        p += 2
    if n > 1:
        f.append((n, 1))
    return f


if __name__ == '__main__':
    import sys
    # reproduce the recorded values
    N0 = 218243025
    fac = factor(N0)
    print(N0, fac)
    # BFF's phi: phi(3 * p_i^k) = p_i^k  (hub 3 dropped from pairs {3,i} when v_3 = 1), identity otherwise
    ch = {}
    for e in divisors(fac):
        if e[0] == 1 and sum(1 for x in e[1:] if x) == 1:
            ch[e] = supp(e) & ~1
    r = theorem(fac, ch)
    print('BFF phi  Z(1) =', r['Z1'], float(r['Z1']), 'coeffs', r['P'])
    base = '../../e7/beyond-bff-2-data/cert/'
    for name in ['best_notcertified_4583103525', 'best_notcertified_13749310575',
                 'best_notcertified_15058768725', 'best_notcertified_16643902275', '5547967425']:
        n = int(name.split('_')[-1])
        fac = factor(n)
        ch = read_cert(base + name + '.txt', len(fac))
        r = theorem(fac, ch)
        print(n, fac, 'Z(1) =', r['Z1'], float(r['Z1']))
