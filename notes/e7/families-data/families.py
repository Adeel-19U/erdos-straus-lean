"""Brief 133 (E7): exponent-free (limit) version of Theorem B (Brief 127, notes/e7/beyond-bff.md).

Rule set R: pairs (a, S) of prime indices, a in S, |S| >= 2, at most one rule per support S.
phi: a modulus with support exactly S and v_a = 1 is replaced by m / p_a (BFF II: R = {(0, {0, i}) : i >= 1}).

Closed forms (families.md, Lemma 1). Put E_i = (p_i^{s_i} - 1)/(p_i - 1), d_i = #{rules (b, {b, i})}.
  y_i = ((p_i - 2 - d_i) p_i^{s_i} + 1 + d_i)/(p_i - 1)
  r_i(s) = E_i / y_i  increases in s_i, limit 1/(p_i - 2 - d_i)            (needs d_i <= p_i - 3)
  r'_a(s) = E'_a / y_a, E'_a = (p_a^{s_a - 1} - 1)/(p_a - 1), increases, limit 1/(p_a (p_a - 2 - d_a))
  ubar_I(s) = prod_{i in I} r_i * ( p_a^-1-version if (a, I) in R ) + #{b not in I : (b, I+b) in R} * prod r_i
So ubar_I(s) <= ubar_I^inf for every exponent vector s >= 1; Theorem B with q = ubar^inf excludes every
covering whose moduli are built from the primes of S (any exponents).  Exact Fractions; Sturm via sympy."""
import sys, itertools, random
from fractions import Fraction as Fr
sys.path.insert(0, '../beyond-bff-data'); sys.path.insert(0, '../bff-data')
from shearer_slab import Zpoly, ev, positive_on_01

def dcount(n, rules):
    d = [0]*n
    for a, S in rules:
        if len(S) == 2:
            (i,) = [j for j in S if j != a]; d[i] += 1
    return d

def ulimit(primes, rules, exact=True):
    """ubar^inf keyed by frozenset of 1-based indices (as shearer_slab.Zpoly expects); None if some d_i > p_i - 3."""
    n = len(primes); d = dcount(n, rules); F = Fr if exact else (lambda a, b=1: a / b)
    if any(d[i] > primes[i] - 3 for i in range(n)): return None
    r = [F(1, primes[i] - 2 - d[i]) for i in range(n)]
    rule_of = {S: a for a, S in rules}
    u = {}
    for k in range(2, n+1):
        for I in itertools.combinations(range(n), k):
            fI = frozenset(I); base = F(1)
            for i in I: base *= r[i]
            val = base * (F(1, primes[rule_of[fI]]) if fI in rule_of else 1)
            ext = sum(1 for b in range(n) if b not in fI and rule_of.get(fI | {b}) == b)
            u[frozenset(i+1 for i in I)] = val + ext * base
    return u

def ufinite(primes, exps, rules):
    """ubar(s) by explicit enumeration of the moduli (as Brief 127's general.alphas), for cross-checks."""
    n = len(primes); alpha = {}
    rule_of = {S: a for a, S in rules}
    for ex in itertools.product(*[range(s+1) for s in exps]):
        S = frozenset(i for i in range(n) if ex[i])
        if not S: continue
        ex = list(ex)
        if S in rule_of and ex[rule_of[S]] == 1: ex[rule_of[S]] = 0
        I = frozenset(i for i in range(n) if ex[i]); b = 1
        for i in I: b *= primes[i]**(exps[i] - ex[i])
        alpha[I] = alpha.get(I, 0) + b
    y = [primes[i]**exps[i] - alpha.get(frozenset([i]), 0) for i in range(n)]
    if min(y) <= 0: return None
    u = {}
    for k in range(2, n+1):
        for I in itertools.combinations(range(n), k):
            dd = 1
            for i in I: dd *= y[i]
            u[frozenset(i+1 for i in I)] = Fr(alpha.get(frozenset(I), 0), dd)
    return u

def zfloat(u, n):
    from functools import lru_cache
    @lru_cache(None)
    def Z(S):
        if len(S) < 2: return 1.0
        m = min(S); rest = S - {m}; acc = Z(rest)
        for k in range(1, len(rest)+1):
            for J in itertools.combinations(sorted(rest), k):
                I = frozenset((m,) + J); acc -= u[I] * Z(S - I)
        return acc
    return Z(frozenset(range(1, n+1)))

def zmin_float(u, n, grid=200):
    """min over a lam-grid of Z(lam*u): float screen of the ray condition."""
    P = Zpoly({k: float(v) for k, v in u.items()}, n) if False else None
    best = 9.0
    for t in range(1, grid+1):
        lam = t / grid
        best = min(best, zfloat({k: lam*v for k, v in u.items()}, n))
    return best

def all_rules(primes):
    n = len(primes); out = []
    for k in range(2, n+1):
        for S in itertools.combinations(range(n), k):
            for a in S: out.append((a, frozenset(S)))
    return out

def bff_rules(n, hub=0):
    return [(hub, frozenset([hub, i])) for i in range(n) if i != hub]

def score(primes, rules):
    u = ulimit(primes, rules, exact=False)
    return -9.0 if u is None else zfloat(u, len(primes))

def search(primes, starts, seed=1, rounds=3):
    """first-improvement hill climb on Z(1) at the limit over single add/remove/replace of rules."""
    n = len(primes); cand = all_rules(primes); rng = random.Random(seed)
    best_rules, best = None, -99.0
    for st in starts:
        cur = list(st); cz = score(primes, cur); improved = True
        while improved:
            improved = False
            order = cand[:]; rng.shuffle(order)
            for r in order:
                new = [x for x in cur if x != r] if r in cur else [x for x in cur if x[1] != r[1]] + [r]
                z = score(primes, new)
                if z > cz + 1e-13: cur, cz, improved = new, z, True
        if cz > best: best_rules, best = cur, cz
    return best_rules, best

def certify(primes, rules):
    u = ulimit(primes, rules, True)
    if u is None: return None, False
    P = Zpoly(u, len(primes)); z = ev(P, Fr(1))
    return z, bool(z > 0 and positive_on_01(P)), P

def desc(primes, rules):
    return ' '.join(sorted('%d:{%s}' % (primes[a], ','.join(str(primes[i]) for i in sorted(S))) for a, S in rules))

def template(primes):
    """Brief 127's scan2 template, in index form: hub 3 drops out of every support without 5; 5 drops out of {5,q}."""
    n = len(primes); R = []
    i3 = primes.index(3) if 3 in primes else None; i5 = primes.index(5) if 5 in primes else None
    for k in range(2, n+1):
        for S in itertools.combinations(range(n), k):
            fS = frozenset(S)
            if i3 is not None and i3 in fS and (i5 is None or i5 not in fS): R.append((i3, fS))
            elif i5 is not None and i5 in fS and len(fS) == 2 and i3 not in fS: R.append((i5, fS))
    return R

INF = None
def ucoord(primes, exps, rules, exact=True):
    """Closed form of ubar(s) with s_i in {1, 2, ...} or INF (= limit in that coordinate). Lemma 1 of families.md."""
    n = len(primes); d = dcount(n, rules); F = Fr if exact else (lambda a, b=1: a / b)
    if any(d[i] > primes[i] - 3 for i in range(n)): return None
    r, rp = [], []
    for i in range(n):
        p, s = primes[i], exps[i]
        if s is INF: r.append(F(1, p - 2 - d[i])); rp.append(F(1, p*(p - 2 - d[i])))
        else:
            t = p**s
            r.append(F(t - 1, (p - 2 - d[i])*t + 1 + d[i])); rp.append(F(t//p - 1, (p - 2 - d[i])*t + 1 + d[i]))
    rule_of = {S: a for a, S in rules}; u = {}
    for k in range(2, n+1):
        for I in itertools.combinations(range(n), k):
            fI = frozenset(I); base = F(1)
            for i in I: base *= r[i]
            if fI in rule_of:
                a = rule_of[fI]; val = F(1)
                for i in I: val *= (rp[i] if i == a else r[i])
            else: val = base
            ext = sum(1 for b in range(n) if b not in fI and rule_of.get(fI | {b}) == b)
            u[frozenset(i+1 for i in I)] = val + ext * base
    return u

def score_s(primes, exps, rules):
    u = ucoord(primes, exps, rules, exact=False)
    return -9.0 if u is None else zfloat(u, len(primes))

def search_s(primes, exps, starts, seed=1):
    n = len(primes); cand = all_rules(primes); rng = random.Random(seed); best_rules, best = None, -99.0
    for st in starts:
        cur = list(st); cz = score_s(primes, exps, cur); improved = True
        while improved:
            improved = False; order = cand[:]; rng.shuffle(order)
            for r in order:
                new = [x for x in cur if x != r] if r in cur else [x for x in cur if x[1] != r[1]] + [r]
                z = score_s(primes, exps, new)
                if z > cz + 1e-13: cur, cz, improved = new, z, True
        if cz > best: best_rules, best = cur, cz
    return best_rules, best

def certify_s(primes, exps, rules):
    u = ucoord(primes, exps, rules, True)
    if u is None: return None, False
    P = Zpoly(u, len(primes)); z = ev(P, Fr(1))
    return z, bool(z > 0 and positive_on_01(P))
