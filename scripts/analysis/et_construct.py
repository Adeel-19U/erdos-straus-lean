# Turn Elsholtz–Tao family matches (from et_families.py) into explicit polynomial families
# x, y, z in k for n = M k + r, in the JSON format that gen_big.py / famOK use.
#   Type I : n(a+b) + c = 4abcd  gives  4/n = 1/(abdn) + 1/(acd) + 1/(bcd)
#   Type II: nc + a + b = 4abcd  gives  4/n = 1/(abd) + 1/(acdn) + 1/(bcdn)
# Families (parameters as in et_families.py; m, c, d, b below are affine in k):
#   I1 (a, d, f):  c = (n + f)/(4ad),  b = (na + c)/f                       [Type I]
#   I2 (a, c, f):  d = (n + f)/(4ac),  b = (na + c)/f                       [Type I]
#   II2 (a, d, f): c = (f + 1)/(4ad),  b = (nc + a)/f                       [Type II]
#   II3 (a, d, e): m = (n + 4a²d + e)/(4ade), c = m, b = e·m − a            [Type II]
# Every result is checked here as a polynomial identity, and again by Lean (famOK).
#   usage: et_construct.py M matches.json out.json
import json, sys

M = int(sys.argv[1]); matches = json.load(open(sys.argv[2])); OUT = sys.argv[3]

def add(p, q):
    n = max(len(p), len(q)); p = p + [0] * (n - len(p)); q = q + [0] * (n - len(q))
    return [a + b for a, b in zip(p, q)]
def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q): out[i + j] += a * b
    return out
def sc(c, p): return [c * a for a in p]
def div(p, c):
    assert all(a % c == 0 for a in p), (p, c); return [a // c for a in p]
def trim(p):
    while len(p) > 1 and p[-1] == 0: p = p[:-1]
    return p

def build(r, tag):
    kind = tag[0]; n = [r, M]
    if kind == "I1":
        _, a, d, f = tag; A, D = [a], [d]
        C = div(add(n, [f]), 4 * a * d); B = div(add(sc(a, n), C), f); typ = 1
    elif kind == "I2":
        _, a, c, f = tag; A, C = [a], [c]
        D = div(add(n, [f]), 4 * a * c); B = div(add(sc(a, n), C), f); typ = 1
    elif kind == "II2":
        _, a, d, f = tag; A, D = [a], [d]
        assert (f + 1) % (4 * a * d) == 0; C = [(f + 1) // (4 * a * d)]
        B = div(add(mul(n, C), A), f); typ = 2
    elif kind == "II3":
        _, a, d, e = tag; A, D = [a], [d]
        m = div(add(n, [4 * a * a * d + e]), 4 * a * d * e); C = m; B = add(sc(e, m), [-a]); typ = 2
    else:
        return None
    if typ == 1:
        x = mul(mul(mul(A, B), D), n); y = mul(mul(A, C), D); z = mul(mul(B, C), D)
    else:
        x = mul(mul(A, B), D); y = mul(mul(mul(A, C), D), n); z = mul(mul(mul(B, C), D), n)
    x, y, z = trim(x), trim(y), trim(z)
    if not all(p[0] > 0 and all(t >= 0 for t in p) for p in (x, y, z)):
        return None              # famOK needs a positive constant term and no negative coefficient
    lhs = sc(4, mul(mul(x, y), z))
    rhs = mul(n, add(add(mul(y, z), mul(x, z)), mul(x, y)))
    assert trim(lhs) == trim(rhs), (r, tag)
    return dict(r=r, M=M, x=x, y=y, z=z, family=list(tag))

out, bad = [], []
for r, tag in matches.items():
    f = build(int(r), tag)
    (out if f else bad).append(f or int(r))
print(f"built {len(out)} families; could not use {len(bad)}: {bad[:10]}")
json.dump(out, open(OUT, "w"))
