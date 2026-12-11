# Build the pieces for classes found by split_search.py: for each piece of r mod M0 split mod
# Q·M0, a congruence witness (okW) or an explicit Elsholtz–Tao family (famOK); writes the JSON
# that gen_split.py turns into ErdosStraus/Split.lean. Everything is re-checked by Lean.
#   usage: split_build.py Q r1,r2,... out.json
import json, sys, os
from math import gcd
from sympy import divisors as sdiv
M0 = int(os.environ.get("M0", "2762760")); Q = int(sys.argv[1]); MM = M0 * Q
CLASSES = ([int(x) for x in sys.argv[2].split(",")] if not sys.argv[2].endswith(".json")
           else json.load(open(sys.argv[2]))); OUTF = sys.argv[3]
HERE = os.path.dirname(os.path.abspath(__file__))
# --- congruence witnesses (okW): Type II (2,a,b,e): e|a+b, n ≡ -e mod 4ab ; Type I (1,a,b,c): n(a+b)+c ≡ 0 mod 4abc
D = sdiv(MM)
def witness(s):
    best = None
    for m in D:
        if m % 4: continue
        k = m // 4
        for a in sdiv(k):
            for b in sdiv(k // a):
                if b < a: continue
                c = k // (a*b)
                if (s*(a+b) + c) % m == 0: return (1, a, b, c)
                if c == 1:
                    for e in sdiv(a+b):
                        if (s + e) % (4*a*b) == 0: return (2, a, b, e)
    return None
sys.argv = ['x', str(MM), '/dev/null', '/dev/null']
src = open(os.path.join(HERE, 'et_construct.py')).read()
src = src.split("out, bad = [], []")[0].replace("matches = json.load(open(sys.argv[2])); ", "")
exec(src)
def inv(a, m):
    try: return pow(a, -1, m)
    except ValueError: return None
def build2(r, tag):
    n = [r, MM]
    kind = tag[0]
    if kind == "I4":
        _, a, b, e = tag; A, B = [a], [b]; C = [(a+b)//e]; Dd = div(add(sc(e, n), [1]), 4*a*b)
    elif kind == "I3":
        _, c, d, f = tag; C, Dd = [c], [d]
        A = div(add(n, [f]), 4*c*d)
        V = div(add(mul(n, n), [4*c*c*d]), f)
        B = div(add(V, n), 4*c*d)
    else:
        return build(r, tag)
    x = mul(mul(mul(A, B), Dd), n); y = mul(mul(A, C), Dd); z = mul(mul(B, C), Dd)
    x, y, z = trim(x), trim(y), trim(z)
    if not all(p[0] > 0 and all(t >= 0 for t in p) for p in (x, y, z)): return None
    lhs = sc(4, mul(mul(x, y), z)); rhs = mul(n, add(add(mul(y, z), mul(x, z)), mul(x, y)))
    assert trim(lhs) == trim(rhs), (r, tag)
    return dict(r=r, M=MM, x=x, y=y, z=z, family=list(tag))
def famtags(s):
    for m in D:
        if m % 4 == 0:
            qq = m // 4
            for a in sdiv(qq):
                b = qq // a
                for e in sdiv(a+b):
                    if gcd(e, 4*a*b) == 1 and (s*e + 1) % m == 0: yield ("I4", a, b, e)
            for f in sdiv(qq):
                g = qq // f
                if f == 1 or gcd(4*g, f) != 1: continue
                for c in sdiv(g):
                    d = g // c
                    if (s + f) % (4*g) == 0 and (s*s + 4*c*c*d) % f == 0: yield ("I3", c, d, f)
        if m % 4 == 0:
            qq = m // 4
            for a in sdiv(qq):
                d = qq // a
                for f in sdiv(4*a*a*d+1):
                    if (s + f) % m == 0: yield ("I1", a, d, f)
            for a in sdiv(qq):
                for d in sdiv(qq // a):
                    e = qq // (a*d)
                    if gcd(4*a*d, e) == 1 and (s + 4*a*a*d + e) % m == 0: yield ("II3", a, d, e)
            for f in sdiv(qq):
                g = qq // f
                if f == 1 or gcd(4*g, f) != 1: continue
                for a in sdiv(g):
                    c = g // a; ia = inv(a, f)
                    if (s + f) % (4*g) == 0 and s % f == (-c*ia) % f: yield ("I2", a, c, f)
        f = m
        for t in [x for x in sdiv(f+1) if x % 4 == 0]:
            ad = t // 4
            for a in sdiv(ad):
                if (s + 4*a*a*(ad//a)) % f == 0: yield ("II2", a, ad//a, f)
W, F, DV, FAIL = [], [], [], []
for r in CLASSES:
    for s in (r + M0 * j for j in range(Q)):
        how = None
        if Q > 1 and s % Q == 0: DV.append(s); continue
        w = witness(s)
        if w: W.append((s, w)); continue
        got = None
        for tag in famtags(s):
            got = build2(s, tag)
            if got: break
        if got: F.append(got)
        else: FAIL.append((s, how))
print("div", len(DV), "wit", len(W), "fam", len(F), "fail", len(FAIL))
if not os.environ.get("ALLOWFAIL"): assert not FAIL
json.dump(dict(M0=M0, Q=Q, classes=CLASSES, div=DV, wit=W, fam=F, fail=[s for s, _ in FAIL]), open(OUTF, 'w'))
