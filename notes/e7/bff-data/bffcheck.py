"""Brief 105: independent re-implementation of Berger-Felzenbaum-Fraenkel 1986 (I) and 1987 (II).
Built from the write-up notes/e7/bff.md (alpha(I), y_i, u_I = alpha(I)/prod y_i), NOT from lit3/bff_funcs.py.
Exact rational arithmetic. A guide, not a proof.

Excluded(n) iff deficient (Lean: 2L <= sigma(L)), or BFF I: psi(n) < 1, or BFF II: F(u) < 1 with
F(u) = sum_{|I|>=2} u_I - sum_{edges {I1,I2} of the Fig. 1 forest} u_I1 u_I2   (g = 1 + F),
with the validity condition (gap G1 in bff.md): every pair-vertex I has sum_{J ~ I} u_J <= 1.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations

FIG1 = [((1,2),(4,5)),((1,2),(3,4)),((1,2),(3,5)),((1,3),(4,5)),((1,3),(2,4)),((1,3),(2,5)),
        ((1,4),(2,3)),((1,5),(2,4)),((1,5),(2,3))]

def geom(p, a, b):            # sum_{k=a}^{b} p^(s-k) style helper: sum_{e=0}^{m-1} p^e
    return sum(p**e for e in range(a, b))

def data(fac):
    """fac = [(p1,s1),...,(pn,sn)] in the chosen labelling (index 1 = fac[0]).
    Returns y (slab-surviving widths, worst case), a1 = alpha({i}) for i>=2, and the per-prime ratios."""
    p1, s1 = fac[0]
    # alpha counts (number of blocks): one set per modulus except the doubled moduli p_i^k (i>=2)
    A1 = geom(p1, 0, s1)                       # alpha({1}) = (p1^s1 - 1)/(p1 - 1)
    A1b = geom(p1, 0, s1 - 1)                  # sum_{k1=2}^{s1} p1^(s1-k1) (moduli p1^k1 with k1>=2)
    y = {1: p1**s1 - A1}
    Ai = {}
    for i, (p, s) in enumerate(fac[1:], start=2):
        Ai[i] = geom(p, 0, s)                  # one-set-per-modulus count for prime i
        y[i] = p**s - 2 * Ai[i]                # alpha({i}) = 2 * Ai[i] after enlargement
    assert all(v > 0 for v in y.values())
    w = Fr(A1, y[1]); z1 = Fr(A1b, y[1])
    z = {1: z1}
    for i in Ai: z[i] = Fr(Ai[i], y[i])
    return w, z

def u_of(I, w, z):
    """u_I = alpha(I) / prod_{i in I} y_i, from the case analysis of alpha(I) (|I| >= 2)."""
    I = tuple(sorted(I))
    r = Fr(1)
    if 1 in I:
        r *= z[1] if len(I) == 2 else w      # alpha({1,i}) uses only k1 >= 2
    for i in I:
        if i != 1: r *= z[i]
    return r

def F_direct(fac, edges=FIG1):
    """sum over all |I|>=2 explicitly (2^n terms) minus forest edges. Slow; for cross-checks."""
    w, z = data(fac); n = len(fac)
    S = sum(u_of(I, w, z) for k in range(2, n+1) for I in combinations(range(1, n+1), k))
    E = sum(u_of(a, w, z) * u_of(b, w, z) for a, b in edges)
    return S - E

def F_fast(fac, edges=FIG1):
    """Same sum in product form: sum_{|I|>=2} u_I = (1+w) prod_{i>=2}(1+z_i) - 1 - w - (1+w-z1) sum_{i>=2} z_i."""
    w, z = data(fac)
    P = Fr(1); Sz = Fr(0)
    for i in range(2, len(fac)+1): P *= 1 + z[i]; Sz += z[i]
    S = (1 + w) * P - 1 - w - (1 + w - z[1]) * Sz
    E = sum(u_of(a, w, z) * u_of(b, w, z) for a, b in edges)
    return S - E

def forest_ok(fac, edges=FIG1):
    """Gap G1: F is multilinear on the box [0,u]; it is maximised at u if every vertex's neighbour sum <= 1."""
    w, z = data(fac)
    nb = {}
    for a, b in edges:
        nb[a] = nb.get(a, 0) + u_of(b, w, z); nb[b] = nb.get(b, 0) + u_of(a, w, z)
    return max(nb.values()) <= 1

def psi(fac):
    """BFF I: psi = sum_{|I|>=2} prod x_i, x_i = ((p^s-1)/(p-1)) / (p^s - (p^s-1)/(p-1))."""
    P = Fr(1); S = Fr(0)
    for p, s in fac:
        a = geom(p, 0, s); x = Fr(a, p**s - a); P *= 1 + x; S += x
    return P - 1 - S

def parse(line):
    t = line.split(); n = int(t[0])
    fac = [tuple(map(int, f.split('^'))) for f in t[1:]]
    return n, sorted(fac)

if __name__ == '__main__':
    fn, cut = sys.argv[1], int(sys.argv[2])
    surv = []; cnt = {'I': 0, 'II': 0}; bad_forest = 0; tested = 0
    for line in open(fn):
        n, fac = parse(line)
        if n >= cut: continue
        tested += 1
        if psi(fac) < 1: cnt['I'] += 1; continue
        if len(fac) >= 5:
            assert fac[0][0] == 3      # p1 = 3 (all odd non-deficient n here are multiples of 3)
            if not forest_ok(fac): bad_forest += 1
            elif F_fast(fac) < 1: cnt['II'] += 1; continue
        surv.append(n)
    print(f"tested {tested} odd non-deficient n < {cut}: BFF I excl {cnt['I']}, BFF II excl {cnt['II']}, "
          f"forest condition failed {bad_forest}, survivors {len(surv)}: {sorted(surv)[:10]}")
