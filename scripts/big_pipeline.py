# Cover of the hard classes mod a large M (a multiple of 840) for gen_tree.py, computed with numpy
# on the hard classes only, so it scales to M in the tens of millions. Each hard class r gets:
#   (3,0,0,0) divisible by a prime p | M/840;  (1|2,a,b,x) a Type I/II congruence witness;
#   (4,0,0,0) an Elsholtz–Tao family (built as an explicit polynomial identity);
#   (0,a,0,0) the square of the unit a mod M;  (0,0,0,0) listed (no reason found).
# Nothing here is trusted: gen_tree.py writes it out and Lean checks every entry.
#   usage: big_pipeline.py M out.json
import json, os, sys, time
from math import gcd
import numpy as np
from sympy import divisors as sdiv, factorint

EXC = [1, 121, 169, 289, 361, 529]
t0 = time.time()
def log(*a): print(f"[{time.time() - t0:6.0f}s]", *a, flush=True)

def inv(a, m):
    try: return pow(a, -1, m)
    except ValueError: return None

_roots = {}
def _prime_power_roots(M):
    """For each prime power p^k of M: residue -> one square root (units only). Computed once."""
    if M not in _roots:
        tabs = []
        for p, k in factorint(M).items():
            pk = p ** k; t = {}
            for x in range(pk):
                if x % p: t.setdefault(x * x % pk, x)
            tabs.append((pk, t))
        _roots[M] = tabs
    return _roots[M]

def unit_sqrt(r, M):
    """A unit a with a² ≡ r (mod M), assembled by CRT from prime-power roots, or None."""
    a, mod = 0, 1
    for pk, t in _prime_power_roots(M):
        x = t.get(r % pk)
        if x is None: return None
        u = ((x - a) * pow(mod, -1, pk)) % pk
        a, mod = a + mod * u, mod * pk
    assert a * a % M == r % M and gcd(a, M) == 1
    return a

def witnesses(M, vals, kind, wa, wb, wx, need=1):
    """Type I/II congruence witnesses with modulus dividing M, smallest moduli first
    (only moduli divisible by `need`, when the rest are known to fail)."""
    for m in sdiv(M):
        if m % 4 or m % need: continue
        idx = np.nonzero(kind < 0)[0]
        if len(idx) == 0: break
        R = vals[idx] % m
        if m > BIG: R = R.astype(object)      # exact integers: R·(a + b) would overflow int64
        q = m // 4
        for a in sdiv(q):
            for b in sdiv(q // a):
                if b < a: continue
                c = q // (a * b)
                if c == 1:
                    for e in sdiv(a + b):
                        hit = ((R + e) % m == 0).astype(bool) & (kind[idx] < 0)
                        j = idx[hit]; kind[j] = 2; wa[j] = a; wb[j] = b; wx[j] = e
                hit = ((R * (a + b) + c) % m == 0).astype(bool) & (kind[idx] < 0)
                j = idx[hit]; kind[j] = 1; wa[j] = a; wb[j] = b; wx[j] = c

CAP = int(os.environ.get("FAMCAP", "64"))   # candidate families kept per class (search cap)
BIG = 2 * 10**9   # moduli above this use Python integers: products of residues could exceed 2^63

def family_tags(M, L, cap=None, need=1):
    """Elsholtz–Tao family classes (modulus dividing M) containing each value of L. At most
    `cap` candidates are kept per value; classes whose candidates all fail to build are reported."""
    cap = cap or CAP
    tags = {}
    def mark(mask, tag):
        for j in np.nonzero(np.asarray(mask, dtype=bool))[0]:
            lst = tags.setdefault(int(j), [])
            if len(lst) < cap: lst.append(tag)
    L0 = L
    for m in sdiv(M):
        if m % need: continue
        # Every test below is modulo a divisor of m, so reduce first; exact integers are needed
        # only when products of two residues mod m can exceed 2^63.
        L = L0 % m
        if m > BIG: L = L.astype(object)
        if m % 4 == 0:
            qq = m // 4
            Lm = L % m
            for a in sdiv(qq):
                d = qq // a
                for f in sdiv(4 * a * a * d + 1): mark((Lm + f) % m == 0, ("I1", a, d, f))
                b = d
                for e in sdiv(a + b):
                    if gcd(e, 4 * a * b) == 1: mark((L * e + 1) % m == 0, ("I4", a, b, e))
            for a in sdiv(qq):
                for d in sdiv(qq // a):
                    e = qq // (a * d)
                    if gcd(4 * a * d, e) == 1: mark((L + 4 * a * a * d + e) % m == 0, ("II3", a, d, e))
            for f in sdiv(qq):
                g = qq // f
                if f == 1 or gcd(4 * g, f) != 1: continue
                base = (L + f) % (4 * g) == 0
                base = np.asarray(base, dtype=bool)
                if not base.any(): continue
                for a in sdiv(g):
                    c = g // a
                    mark(base & ((L * a + c) % f == 0), ("I2", a, c, f))
                    mark(base & ((L * L + 4 * a * a * c) % f == 0), ("I3", a, c, f))
        f = m
        for t in [x for x in sdiv(f + 1) if x % 4 == 0]:
            ad = t // 4
            for a in sdiv(ad): mark((L + 4 * a * a * (ad // a)) % f == 0, ("II2", a, ad // a, f))
    return tags

# Explicit identities (same constructions as et_construct.py and split_build.py).
def add(p, q):
    n = max(len(p), len(q)); p = p + [0] * (n - len(p)); q = q + [0] * (n - len(q))
    return [x + y for x, y in zip(p, q)]
def mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q): out[i + j] += x * y
    return out
def sc(c, p): return [c * x for x in p]
class NoDiv(Exception): pass
def div(p, c):
    if any(x % c for x in p): raise NoDiv
    return [x // c for x in p]
def trim(p):
    while len(p) > 1 and p[-1] == 0: p = p[:-1]
    return p
def build(r, tag, M):
    n = [r, M]; k = tag[0]
    try:
        if k == "I1":
            _, a, d, f = tag; A, Dd = [a], [d]
            C = div(add(n, [f]), 4 * a * d); B = div(add(sc(a, n), C), f); typ = 1
        elif k == "I2":
            _, a, c, f = tag; A, C = [a], [c]
            Dd = div(add(n, [f]), 4 * a * c); B = div(add(sc(a, n), C), f); typ = 1
        elif k == "I3":
            _, c, d, f = tag; C, Dd = [c], [d]
            A = div(add(n, [f]), 4 * c * d)
            B = div(add(div(add(mul(n, n), [4 * c * c * d]), f), n), 4 * c * d); typ = 1
        elif k == "I4":
            _, a, b, e = tag; A, B = [a], [b]; C = [(a + b) // e]
            Dd = div(add(sc(e, n), [1]), 4 * a * b); typ = 1
        elif k == "II2":
            _, a, d, f = tag; A, Dd = [a], [d]; C = [(f + 1) // (4 * a * d)]
            B = div(add(mul(n, C), A), f); typ = 2
        else:
            _, a, d, e = tag; A, Dd = [a], [d]
            mm = div(add(n, [4 * a * a * d + e]), 4 * a * d * e); C = mm; B = add(sc(e, mm), [-a]); typ = 2
    except NoDiv:
        return None
    if typ == 1: x = mul(mul(mul(A, B), Dd), n); y = mul(mul(A, C), Dd); z = mul(mul(B, C), Dd)
    else: x = mul(mul(A, B), Dd); y = mul(mul(mul(A, C), Dd), n); z = mul(mul(mul(B, C), Dd), n)
    x, y, z = trim(x), trim(y), trim(z)
    if not all(p[0] > 0 and all(t >= 0 for t in p) for p in (x, y, z)): return None
    assert trim(sc(4, mul(mul(x, y), z))) == trim(mul(n, add(add(mul(y, z), mul(x, z)), mul(x, y))))
    return dict(r=r, M=M, x=x, y=y, z=z, family=list(tag))

def first_family(r, tl, M):
    for tag in tl:
        f = build(r, tag, M)
        if f: return f
    return None

if __name__ == "__main__":
    M = int(sys.argv[1]); OUT = sys.argv[2]
    assert M % 840 == 0
    hard = np.array(sorted(840 * t + e for t in range(M // 840) for e in EXC), dtype=np.int64)
    kind = np.full(len(hard), -1, dtype=np.int64)          # -1 = open
    wa = np.zeros(len(hard), dtype=np.int64); wb = np.zeros_like(wa); wx = np.zeros_like(wa)
    for p in [p for p in factorint(M // 840) if p > 7]:
        kind[(kind < 0) & (hard % p == 0)] = 3
    log("hard", len(hard), "divisor", int((kind == 3).sum()))
    witnesses(M, hard, kind, wa, wb, wx)
    log("witness", int(((kind == 1) | (kind == 2)).sum()), "open", int((kind < 0).sum()))
    open_idx = np.nonzero(kind < 0)[0]
    sqroot = {}
    for i in open_idx:
        s = unit_sqrt(int(hard[i]), M)
        if s is not None: sqroot[int(i)] = s
    log("squares of units", len(sqroot))
    cand = np.array([i for i in open_idx if int(i) not in sqroot], dtype=np.int64)
    L = hard[cand]
    log("non-square open", len(L))
    tags = family_tags(M, L)
    log("family matches", len(tags))
    fams = []; capped = 0
    for j, tl in tags.items():
        f = first_family(int(L[j]), tl, M)
        if f: fams.append(f); kind[cand[j]] = 4
        elif len(tl) >= CAP: capped += 1
    log("families built", len(fams), f"(classes whose {CAP} candidates all failed: {capped})")
    entries, extra = {}, []
    for i, r in enumerate(hard.tolist()):
        k = int(kind[i])
        if k in (1, 2): entries[r] = (k, int(wa[i]), int(wb[i]), int(wx[i]))
        elif k in (3, 4): entries[r] = (k, 0, 0, 0)
        elif i in sqroot: entries[r] = (0, sqroot[i], 0, 0)
        else: entries[r] = (0, 0, 0, 0); extra.append(r)
    nsq = len(sqroot)
    log(f"divisor {int((kind == 3).sum())}, witness {int(((kind == 1) | (kind == 2)).sum())}, family {len(fams)}, "
        f"square {nsq}, listed {len(extra)}; exceptions {nsq + len(extra)}")
    json.dump(dict(M=M, entries=[[r, *w] for r, w in entries.items()], fams=fams, extra=extra), open(OUT, "w"))
