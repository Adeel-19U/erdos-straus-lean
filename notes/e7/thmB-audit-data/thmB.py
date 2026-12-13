"""Brief 132: independent implementation of Theorem B (beyond-bff.md §2-4) for an ARBITRARY enlargement map phi.
Written from the statement only (no code shared with beyond-bff-data/).
  phi: dict divisor m>1 of N -> divisor phi(m) of m with phi(m)>1.
  alpha(I) = sum_{m | N, m>1, supp phi(m) = I} prod_{i in I} p_i^(s_i - v_i(phi(m)))
  y_i = p_i^s_i - alpha({i}); ubar_I = alpha(I)/prod_{i in I} y_i  (|I| >= 2)
  Z(lam) = sum over independent sets F of the graph {I : |I|>=2, alpha(I)>0}, I~J iff I∩J≠∅, of prod (-lam ubar_I)
Z is computed by backtracking over VERTICES (index sets), not by the prime-recursion used in Brief 127."""
from fractions import Fraction as Fr
import itertools, random

def factor(N):
    f = []; p = 2
    while p * p <= N:
        if N % p == 0:
            s = 0
            while N % p == 0: N //= p; s += 1
            f.append((p, s))
        p += 1
    if N > 1: f.append((N, 1))
    return f

def divisors(N):
    ds = [1]
    for p, s in factor(N):
        ds = [d * p ** e for d in ds for e in range(s + 1)]
    return sorted(d for d in ds if d > 1)

def vexp(m, p):
    e = 0
    while m % p == 0: m //= p; e += 1
    return e

def support(m, fac):
    return frozenset(i for i, (p, _) in enumerate(fac) if m % p == 0)

def alphas(N, fac, phi):
    al = {}
    for m, pm in phi.items():
        assert m % pm == 0 and pm > 1 and N % m == 0
        I = support(pm, fac); b = 1
        for i in I:
            p, s = fac[i]; b *= p ** (s - vexp(pm, p))
        al[I] = al.get(I, 0) + b
    return al

def weights(N, fac, phi):
    al = alphas(N, fac, phi)
    y = [p ** s - al.get(frozenset([i]), 0) for i, (p, s) in enumerate(fac)]
    if min(y) <= 0: return y, None
    u = {}
    for I, a in al.items():
        if len(I) >= 2 and a > 0:
            d = 1
            for i in I: d *= y[i]
            u[I] = Fr(a, d)
    return y, u

def zpoly(u):
    """coefficients c[k] = sum over independent k-sets of prod ubar (Z(lam) = sum (-lam)^k c[k])."""
    V = sorted(u, key=lambda I: (sorted(I)))
    c = {}
    def rec(j, used, k, w):
        c[k] = c.get(k, 0) + w
        for t in range(j, len(V)):
            I = V[t]
            if not (I & used): rec(t + 1, used | I, k + 1, w * u[I])
    rec(0, frozenset(), 0, Fr(1))
    K = max(c)
    return [(-1) ** k * c.get(k, 0) for k in range(K + 1)]

def ev(P, x):
    r = 0
    for a in reversed(P): r = r * x + a
    return r

def positive_on_01(P):
    """exact: P(0)=1>0, P(1)>0 and no root of P in [0,1] (Sturm via sympy, exact rationals)."""
    if ev(P, Fr(1)) <= 0: return False
    if len(P) == 1: return True
    import sympy
    x = sympy.Symbol('x')
    poly = sympy.Poly([sympy.Rational(a.numerator, a.denominator) for a in reversed(P)], x)
    return poly.count_roots(0, 1) == 0

def bound(N, fac, phi, exact=True):
    """Theorem B's guaranteed uncovered count prod(y)*Z(1), or None if the hypothesis fails."""
    y, u = weights(N, fac, phi)
    if u is None: return None
    P = zpoly(u) if u else [Fr(1)]
    if exact:
        if not positive_on_01(P): return None
    else:
        if min(float(ev(P, Fr(k, 200))) for k in range(201)) <= 0: return None
    Y = 1
    for v in y: Y *= v
    return Y * ev(P, Fr(1))

def phi_id(N): return {m: m for m in divisors(N)}

def phi_random(N, rng, p_keep=0.5):
    out = {}
    for m in divisors(N):
        if rng.random() < p_keep: out[m] = m
        else: out[m] = rng.choice(divisors(m))
    return out

def phi_bff(N, fac, hub):
    """BFF II: phi(p_hub * q^k) = q^k (q != hub, k>=1), identity otherwise."""
    ph = fac[hub][0]; out = {}
    for m in divisors(N):
        S = support(m, fac)
        if len(S) == 2 and hub in S and vexp(m, ph) == 1: out[m] = m // ph
        else: out[m] = m
    return out
