# Fast integer-coefficient search for polynomial witnesses (x, y, z) in k for n = M*k + r.
# Ansatz: x = (n + d)/4, N = n*x, u = c*m with m in {1, n, x, N} (each divides N),
#         y = (N + u)/d, z = (N/m) * y / c.  All divisibility checked coefficient-wise.
# usage: families3.py q out.json [maxd] [maxc]
import json, sys

q = int(sys.argv[1]); M = 840 * q
MAXD = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
MAXC = int(sys.argv[4]) if len(sys.argv) > 4 else 3000
EXC = [1, 121, 169, 289, 361, 529]
QR = {(a * a) % q for a in range(1, q)}

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): out[i + j] += x * y
    return out
def add(a, b):
    n = max(len(a), len(b)); a = a + [0]*(n-len(a)); b = b + [0]*(n-len(b))
    return [x + y for x, y in zip(a, b)]
def divc(a, c): return [x // c for x in a] if all(x % c == 0 for x in a) else None
def pos(p): return p[0] > 0 and all(x >= 0 for x in p)

def find(r):
    n = [r, M]                                     # coefficients, constant first
    for d in range(1, MAXD):
        if (r + d) % 4: continue
        x = [(r + d) // 4, M // 4]
        N = mul(n, x)
        nn2, xx2 = mul(n, n), mul(x, x)
        opts = (("1", [1], mul(N, N)), ("n", n, mul(N, x)), ("x", x, mul(N, n)), ("N", N, N),
                ("n2", nn2, xx2), ("x2", xx2, nn2), ("n2x", mul(nn2, x), x), ("nx2", mul(n, xx2), n))
        for mname, m, Q in opts:          # Q = N^2 / m
            for c in range(1, MAXC):
                y = divc(add(N, [c * t for t in m]), d)
                if y is None: continue
                z = divc(add(Q, [c * t for t in N]), c * d)
                if z is None or not (pos(x) and pos(y) and pos(z)): continue
                for kk in range(4):
                    ev = lambda p: sum(co * kk**i for i, co in enumerate(p))
                    X, Y, Z, nv = ev(x), ev(y), ev(z), ev(n)
                    assert 4*X*Y*Z == nv*(Y*Z + X*Z + X*Y)
                return dict(r=r, M=M, d=d, m=mname, c=c, x=x, y=y, z=z)
    # Second ansatz: x = a*n, then (4a-1)/(a n) = 1/y + 1/z with y = (a n + u)/(4a-1), z = a n (a n + u)/((4a-1) u)
    for a in range(1, MAXD // 4):
        D = 4 * a - 1
        x = [a * r, a * M]; N = x
        for mname, m, Nm in (("1", [1], N), ("n", n, [a])):
            for c in range(1, MAXC):
                y = divc(add(N, [c * t for t in m]), D)
                if y is None: continue
                z = divc(mul(Nm, y), c)
                if z is None or not (pos(y) and pos(z)): continue
                for kk in range(4):
                    ev = lambda p: sum(co * kk**i for i, co in enumerate(p))
                    X, Y, Z, nn = ev(x), ev(y), ev(z), ev(n)
                    assert 4*X*Y*Z == nn*(Y*Z + X*Z + X*Y)
                return dict(r=r, M=M, d=-a, m=mname, c=c, x=x, y=y, z=z)
    return None

if __name__ == "__main__":
    targets = [r for r in range(M) if r % 840 in EXC and r % q not in QR and r % q != 0]
    found, miss = [], []
    for r in targets:
        f = find(r)
        (found if f else miss).append(f or r)
    print("q", q, "targets", len(targets), "found", len(found), "missing", miss)
    json.dump(found, open(sys.argv[2], "w"))
