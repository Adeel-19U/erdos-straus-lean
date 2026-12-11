# Find polynomial-in-k witnesses (x, y, z) with 4/n = 1/x + 1/y + 1/z
# for n = M*k + r, for every residue r = 1 (mod 4) modulo M = 840.
import sympy as sp, json, sys

M = 840
k = sp.symbols('k')

def intpoly(num, den=1):
    q, rem = sp.div(sp.Poly(sp.expand(num), k, domain='QQ'), sp.Poly(den, k, domain='QQ'))
    if not rem.is_zero: return False, None
    return all(c.is_integer for c in q.all_coeffs()), q

def find(r):
    n = M*k + r
    for d in range(1, 200):
        if (r + d) % 4: continue
        x = sp.expand((n + d) / 4)
        N = sp.expand(n * x)
        for mname, m in (("1", 1), ("n", n), ("x", x), ("nx", N)):
            for c in range(1, 400):
                u = sp.expand(c * m)
                ok, py = intpoly(N + u, d)
                if not ok: continue
                y = py.as_expr()
                ok, pz = intpoly(N * y, u)
                if not ok: continue
                z = pz.as_expr()
                # positivity for k >= 0: all coefficients nonnegative and constant > 0
                if all(c_ >= 0 for c_ in sp.Poly(y, k).all_coeffs()) and \
                   all(c_ >= 0 for c_ in sp.Poly(z, k).all_coeffs()) and \
                   y.subs(k, 0) > 0 and z.subs(k, 0) > 0:
                    assert sp.expand(4*x*y*z - n*(y*z + x*z + x*y)) == 0
                    return dict(r=r, d=d, x=str(x), y=str(y), z=str(z))
    return None

res, miss = [], []
for r in range(1, M, 4):
    f = find(r)
    (res if f else miss).append(f or r)
print("covered", len(res), "missing", miss, file=sys.stderr)
json.dump(res, open(sys.argv[1], "w"))
