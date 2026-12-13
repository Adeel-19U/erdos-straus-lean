#!/usr/bin/env python3
"""Erdős–Straus over F_q[t] (Brief 111).  [computed; a search, not a proof]

Monic analogue ES_q(A):  A/P = 1/x + 1/y + 1/z  with x, y, z MONIC in F_q[t]
(monic = the standard analogue of "positive"), P monic irreducible, P ∤ A.

Search (exhaustive in characteristic >= 5, see es-ffield.md §2):
exactly one denominator x has degree d - deg A; put N = A x - P ("the e"),
deg N < d, N ≡ -P (mod A).  Enumerate N by increasing degree k, then solve the
two-term monic problem N/(P x) = 1/y + 1/z via D1*D2 = W^2, W = P x,
y = (W + D1)/N, z = (W + D2)/N.  kmin(P) = least deg N that works.
In characteristic 3 the search covers only the shape with one term of least
degree (the other shape, three terms of equal smaller degree, is not searched).

usage: es_ffield.py q A d [sample]   A as coefficient list low->high, e.g. 0,1 for t
"""
import sys, itertools, random, json
import flint

def setup(q):
    p = {3:3,5:5,7:7,9:3,11:11,13:13,25:5,27:3}[q]
    k = {3:1,5:1,7:1,9:2,11:1,13:1,25:2,27:3}[q]
    F = flint.fq_default_ctx(p, k)
    R = flint.fq_default_poly_ctx(F)
    elems = [F(0)] + [F.gen()**i for i in range(q-1)] if k > 1 else [F(i) for i in range(q)]
    elems = list({str(e): e for e in elems}.values())
    assert len(elems) == q
    return F, R, elems

def monic_polys(R, elems, deg):
    for coeffs in itertools.product(elems, repeat=deg):
        yield R(list(coeffs) + [1])

def polys_exact_deg(R, elems, deg):
    nz = [e for e in elems if not e.is_zero()]
    for lead in nz:
        for coeffs in itertools.product(elems, repeat=deg):
            yield R(list(coeffs) + [lead])

def divisors_sq(fac):
    """monic divisors of W^2 given factor list of W (monic)."""
    items = [(f, 2*e) for f, e in fac]
    divs = [None]
    out = []
    def rec(i, cur):
        if i == len(items):
            out.append(cur); return
        f, e = items[i]
        pw = cur
        for j in range(e+1):
            rec(i+1, pw)
            pw = pw * f
    return items, rec, out

def solve_two(R, units, N, W):
    """monic y,z with 1/y+1/z = N/W (gcd(N,W)=1, W monic). Return (y,z) or None."""
    _, fac = W.factor()
    items = [(f, 2*e) for f, e in fac]
    W2 = W * W
    def gen(i, cur):
        if i == len(items):
            yield cur; return
        f, e = items[i]
        pw = cur
        for _ in range(e+1):
            yield from gen(i+1, pw)
            pw = pw * f
    for delta in gen(0, R(1)):
        for lam in units:
            D1 = delta * lam
            s = W + D1
            if s.is_zero():
                continue
            if not (s % N).is_zero():
                continue
            y = s // N
            if not y.is_monic():
                continue
            D2 = W2 // D1
            z = (W + D2) // N
            if z.is_zero() or not z.is_monic():
                continue
            return y, z
    return None

def kmin(R, elems, units, A, P):
    d, a = P.degree(), A.degree()
    r = (-P) % A  # N ≡ -P mod A
    for k in range(0, d):
        # N of degree exactly k with N ≡ r (mod A): N = r + A*s
        cands = []
        if k < a:
            if not r.is_zero() and r.degree() == k:
                cands = [r]
        else:
            cands = (r + A*s for s in polys_exact_deg(R, elems, k - a))
        for N in cands:
            if N.degree() != k:
                continue
            x, rem = divmod(P + N, A)
            assert rem.is_zero() and x.is_monic() and x.degree() == d - a
            W = P * x
            sol = solve_two(R, units, N, W)
            if sol:
                y, z = sol
                # exact check: A x y z == P (y z + x z + x y)
                assert A*x*y*z == P*(y*z + x*z + x*y)
                return k, (N, x, y, z)
    return None, None

def main():
    q = int(sys.argv[1]); Acoef = [int(c) for c in sys.argv[2].split(',')]
    dmax = int(sys.argv[3]); sample = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    F, R, elems = setup(q)
    units = [e for e in elems if not e.is_zero()]
    A = R([F(c) for c in Acoef])
    random.seed(1)
    res = {}
    for d in range(max(2, A.degree()+1), dmax+1):
        if sample and q**d > sample * 4 * d:
            Ps = []
            while len(Ps) < sample:
                P = R([random.choice(elems) for _ in range(d)] + [1])
                if P.is_irreducible() and not (A % P).is_zero(): Ps.append(P)
        else:
            Ps = [P for P in monic_polys(R, elems, d) if P.is_irreducible() and not (A % P).is_zero()]
        hist, worst, fails = {}, None, []
        for P in Ps:
            k, wit = kmin(R, elems, units, A, P)
            if k is None:
                fails.append(str(P)); continue
            hist[k] = hist.get(k, 0) + 1
            if worst is None or k > worst[0]:
                worst = (k, str(P), [str(w) for w in wit])
        res[d] = dict(n=len(Ps), sampled=bool(sample and q**d > sample*4*d), hist=hist, fails=fails[:20], nfail=len(fails), worst=worst)
        print(json.dumps({'q': q, 'A': str(A), 'd': d, **res[d]}), flush=True)

if __name__ == '__main__':
    import os
    main(); sys.stdout.flush(); os._exit(0)
