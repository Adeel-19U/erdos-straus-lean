# Exact membership of a profinite point in the Elsholtz–Tao families (Prop. 1.9, arXiv:1107.1010).
#
# A point is given by integers R_l at finitely many primes l (its l-adic value is the integer R_l)
# and one integer T at every other prime ("R on S, T elsewhere"; usually T = 1). For such a point
# xi, each family reduces to a finite check per pair of "small" parameters, because the large
# parameter (f or e) must divide a profinite number eta = F(xi) whose divisors can be listed
# exactly: at primes outside S, eta is the integer F(T); at a prime l in S, eta has the l-adic
# valuation of the integer F(R_l). So the search is exhaustive in the large parameter and bounded
# only in the small pair. Families, with n = xi (I = Type I, II = Type II):
#   I1  (a,d):  n ≡ -f (mod 4ad),            f | 4a²d + 1
#   I2  (a,c):  n ≡ -f (mod 4ac),            f | a·n + c,     gcd(f, 4ac) = 1
#   I3  (c,d):  n ≡ -f (mod 4cd),            f | n² + 4c²d,   gcd(f, 4cd) = 1
#   I4  (a,b):  e·n ≡ -1 (mod 4ab),          e | a + b,       gcd(e, 4ab) = 1
#   II1 (a,b):  n ≡ -e (mod 4ab),            e | a + b,       gcd(e, 4ab) = 1
#   II2 (a,d):  f | n + 4a²d,                f ≡ -1 (mod 4ad)
#   II3 (a,d):  n ≡ -e (mod 4ad),            e | n + 4a²d,    gcd(e, 4ad) = 1
# ("f | n + 4a²d" means: the residue class of n mod f is -4a²d.) Every hit is re-checked by
# `verify`, which builds the Section 10 solution for an integer n in the class and tests
# 4xyz = n(xy + yz + zx). Search guide only: nothing here is a proof.
from math import gcd, isqrt
from functools import lru_cache
from sympy import factorint

class Point:
    """R: prime -> integer (the point's l-adic value, known to precision prec[l] digits; default
    exact). T: the value at every other prime, or None if unknown there (then only moduli supported
    on the primes of R, within precision, can be used)."""
    def __init__(self, R, T=1, prec=None):
        self.R = dict(R); self.T = T; self.prec = dict(prec or {})
    def _split(self, m):
        parts, rest = [], m
        for l in self.R:
            k = 0
            while rest % l == 0: rest //= l; k += 1
            if k:
                if k > self.prec.get(l, 10**9): return None
                parts.append((l, k))
        if rest > 1 and self.T is None: return None
        return parts, rest
    def known(self, m): return self._split(m) is not None
    def mod(self, m):
        """xi mod m (CRT), or None if the point does not determine it."""
        sp = self._split(m)
        if sp is None: return None
        parts, rest = sp
        x, M = 0, 1
        for l, k in parts:
            lk = l ** k
            t = ((self.R[l] - x) * pow(M, -1, lk)) % lk
            x, M = x + M * t, M * lk
        if rest > 1:
            t = ((self.T - x) * pow(M, -1, rest)) % rest
            x, M = x + M * t, M * rest
        return x % m
    def divisors(self, F, cap=40):
        """Positive divisors of the profinite number F(xi), as far as the point determines them:
        F an integer polynomial given as a function on integers. At l in R the valuation is
        v_l(F(R_l)), capped at the known precision."""
        fac = {}
        if self.T is not None:
            FT = F(self.T)
            if FT == 0: return None   # infinite support: not handled
            for q, e in _factor(abs(FT)):
                if q not in self.R: fac[q] = e
        for l, r in self.R.items():
            v = F(r); c = min(cap, self.prec.get(l, cap))
            k = 0
            while k < c and v % l == 0: v //= l; k += 1
            if k: fac[l] = k
        ds = [1]
        for q, e in fac.items():
            ds = [d * q ** i for d in ds for i in range(e + 1)]
        return ds

@lru_cache(maxsize=1 << 20)
def _fac(n): return tuple(sorted(factorint(n).items()))
def _factor(n): return _fac(n) if n > 1 else ()

def sdivs(n):
    ds = [1]
    for q, e in _factor(n): ds = [d * q ** i for d in ds for i in range(e + 1)]
    return ds

def pairs(B, ppow=None):
    """Pairs with x·y <= B; with ppow = (p, k), also every such pair with x or y (or both, split)
    multiplied by p^i for 1 <= i <= k, so that small pairs carrying a high power of p are reached."""
    for x in range(1, B + 1):
        for y in range(1, B // x + 1):
            yield x, y
            if ppow:
                p, k = ppow
                for i in range(1, k + 1):
                    for i1 in range(i + 1):
                        yield x * p ** i1, y * p ** (i - i1)

def hits(P, B, fams=("I1", "I2", "I3", "I4", "II1", "II2", "II3"), need=None, first=False, ppow=None):
    """All family classes containing the point P with small pair x·y <= B (and the large parameter
    unrestricted). need: a prime that must divide the class modulus (true for every class that
    contains a near-square at that prime). Only classes the point determines are reported."""
    out = []
    F = set(fams)
    def rec(fam, m, r, par):
        if need and m % need: return False
        if not P.known(m): return False
        assert P.mod(m) == r % m
        out.append((fam, par, m, r % m))
        return first
    for x, y in pairs(B, ppow):
        m = 4 * x * y; xm = P.mod(m)              # None: the point does not determine it
        if xm is not None and F & {"II1", "I4"} and x <= y:      # (a, b) = (x, y)
            for e in sdivs(x + y):
                if gcd(e, m) != 1: continue
                if "II1" in F and (xm + e) % m == 0 and rec("II1", m, -e, (x, y, e)): return out
                if "I4" in F and (xm * e + 1) % m == 0 and rec("I4", m, -pow(e, -1, m), (x, y, e)): return out
        a = c = x; d = y                          # (a, d) for I1, II2, II3; (a, c) for I2; (c, d) for I3
        if xm is not None and "I1" in F:
            for f in sdivs(4 * a * a * d + 1):
                if (xm + f) % m == 0 and rec("I1", m, -f, (a, d, f)): return out
        if F & {"II2", "II3"}:
            for f in P.divisors(lambda t: t + 4 * a * a * d) or []:
                if "II2" in F and f > 1 and (f + 1) % m == 0 and rec("II2", f, -4 * a * a * d, (a, d, f)): return out
                if "II3" in F and xm is not None and gcd(f, m) == 1 and (xm + f) % m == 0:
                    if rec("II3", m * f, -4 * a * a * d - f, (a, d, f)): return out
        if xm is not None and "I2" in F:          # (a, c) = (x, y)
            cc = y
            for f in P.divisors(lambda t: a * t + cc) or []:
                if gcd(f, m) == 1 and (xm + f) % m == 0:
                    r = _crt(-f, m, (-cc * pow(a, -1, f)) % f if f > 1 else 0, f)
                    if rec("I2", m * f, r, (a, cc, f)): return out
        if xm is not None and "I3" in F:          # (c, d) = (x, y)
            for f in P.divisors(lambda t: t * t + 4 * c * c * d) or []:
                if gcd(f, m) == 1 and (xm + f) % m == 0 and P.known(m * f):
                    r = _crt(-f, m, P.mod(f), f)
                    if rec("I3", m * f, r, (c, d, f)): return out
    return out

def _crt(r1, m1, r2, m2):
    t = ((r2 - r1) * pow(m1, -1, m2)) % m2 if m2 > 1 else 0
    return (r1 + m1 * t) % (m1 * m2)

def solution(fam, par, n):
    """The Section 10 tuple (a,b,c,d,e,f) for an integer n in the family class, mapped to (x,y,z)."""
    if fam == "I1":
        a, d, f = par; e = (4 * a * a * d + 1) // f; b = (n + f) // (4 * a * d) * e - a; c = (n + f) // (4 * a * d)
        return a * b * d * n, a * c * d, b * c * d
    if fam == "I2":
        a, c, f = par; b = (n * a + c) // f; d = (n + f) // (4 * a * c)
        return a * b * d * n, a * c * d, b * c * d
    if fam == "I3":
        c, d, f = par; a = (n + f) // (4 * c * d); b = (n * n + 4 * c * c * d + n * f) // (4 * c * d * f)
        return a * b * d * n, a * c * d, b * c * d
    if fam == "I4":
        a, b, e = par; c = (a + b) // e; d = (n * e + 1) // (4 * a * b)
        return a * b * d * n, a * c * d, b * c * d
    if fam == "II1":
        a, b, e = par; c = (a + b) // e; d = (n + e) // (4 * a * b)
        return a * b * d, a * c * d * n, b * c * d * n
    if fam == "II2":
        a, d, f = par; c = (f + 1) // (4 * a * d); b = c * ((n + 4 * a * a * d) // f) - a
        return a * b * d, a * c * d * n, b * c * d * n
    if fam == "II3":
        a, d, e = par; b = (n + e) // (4 * a * d); c = (n + 4 * a * a * d + e) // (4 * a * d * e)
        return a * b * d, a * c * d * n, b * c * d * n

def verify(fam, par, m, r):
    """Exact check that the class r mod m is solvable by the family's polynomials: with
    n = r + m·K, the Section 10 values x, y, z are polynomials in K with integer coefficients,
    positive leading coefficients, and 4xyz = n(xy + yz + zx) holds identically."""
    import sympy as sp
    K = sp.symbols("K")
    n = r + m * K
    try:
        xyz = solution_sym(fam, par, n)
    except ZeroDivisionError:
        return False
    for v in xyz:
        P = sp.Poly(sp.expand(v), K)
        if any(not c.is_integer for c in P.all_coeffs()) or P.LC() <= 0: return False
    x, y, z = xyz
    return sp.expand(4 * x * y * z - n * (x * y + y * z + x * z)) == 0

def solution_sym(fam, par, n):
    """solution() with exact rational division, for symbolic n."""
    import sympy as sp
    R = sp.Rational
    if fam == "I1":
        a, d, f = par; e = R(4 * a * a * d + 1, f); c = (n + f) / (4 * a * d); b = c * e - a
        return a * b * d * n, a * c * d, b * c * d
    if fam == "I2":
        a, c, f = par; b = (n * a + c) / f; d = (n + f) / (4 * a * c)
        return a * b * d * n, a * c * d, b * c * d
    if fam == "I3":
        c, d, f = par; a = (n + f) / (4 * c * d); b = (n * n + 4 * c * c * d + n * f) / (4 * c * d * f)
        return a * b * d * n, a * c * d, b * c * d
    if fam == "I4":
        a, b, e = par; c = R(a + b, e); d = (n * e + 1) / (4 * a * b)
        return a * b * d * n, a * c * d, b * c * d
    if fam == "II1":
        a, b, e = par; c = R(a + b, e); d = (n + e) / (4 * a * b)
        return a * b * d, a * c * d * n, b * c * d * n
    if fam == "II2":
        a, d, f = par; c = R(f + 1, 4 * a * d); b = c * (n + 4 * a * a * d) / f - a
        return a * b * d, a * c * d * n, b * c * d * n
    if fam == "II3":
        a, d, e = par; b = (n + e) / (4 * a * d); c = (n + 4 * a * a * d + e) / (4 * a * d * e)
        return a * b * d, a * c * d * n, b * c * d * n
