"""Brief 127: BFF-Shearer with a general enlargement map, by explicit enumeration of moduli (divisors d>1 of N).
Rule set R = set of pairs (a, S): every modulus m with support exactly S (a in S, |S| >= 2) and v_a(m) = 1 is
replaced by m/p_a (a superset class). Rules are applied in a fixed order, at most once per modulus.
For each resulting modulus m' with support I: blocks = prod_{i in I} p_i^(s_i - v_i(m')); alpha(I) += blocks.
y_i = p_i^s_i - alpha({i}) (> 0 required);  ubar_I = alpha(I)/prod_{i in I} y_i;  test Z(lam*ubar) > 0 on [0,1].
Exact Fractions for the final test; float Z(1) for the local search."""
import sys, itertools, random
from fractions import Fraction as Fr
from shearer_slab import Zpoly, ev, positive_on_01, fac_of

def alphas(fac, rules):
    n = len(fac); alpha = {}
    for ex in itertools.product(*[range(s+1) for _, s in fac]):
        S = frozenset(i for i in range(n) if ex[i])
        if not S: continue
        ex = list(ex)
        for (a, T) in rules:
            if T == S and ex[a] == 1:
                ex[a] = 0; break
        I = frozenset(i for i in range(n) if ex[i])
        b = 1
        for i in I: b *= fac[i][0]**(fac[i][1] - ex[i])
        alpha[I] = alpha.get(I, 0) + b
    return alpha

def ubar(fac, rules, exact=True):
    al = alphas(fac, rules); n = len(fac)
    y = [p**s - al.get(frozenset([i]), 0) for i, (p, s) in enumerate(fac)]
    if min(y) <= 0: return None
    u = {}
    for k in range(2, n+1):
        for I in itertools.combinations(range(n), k):
            fI = frozenset(I); d = 1
            for i in I: d *= y[i]
            a = al.get(fI, 0)
            u[frozenset(i+1 for i in I)] = Fr(a, d) if exact else a / d
    return u

def zfloat(u, n):
    # same recursion as Zpoly, floats, lam = 1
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

def all_rules(n):
    out = []
    for k in range(2, n+1):
        for S in itertools.combinations(range(n), k):
            for a in S: out.append((a, frozenset(S)))
    return out

def search(fac, iters=4000, seed=1, start=None):
    n = len(fac); cand = all_rules(n); rng = random.Random(seed)
    cur = list(start or []); u = ubar(fac, cur, False); best = zfloat(u, n) if u else -9
    improved = True
    while improved:                      # first-improvement hill climb over single add/remove
        improved = False
        order = cand[:]; rng.shuffle(order)
        for r in order:
            new = [x for x in cur if x != r] if r in cur else cur + [r]
            # one rule per support S: drop conflicting rules with same S
            if r not in cur: new = [x for x in cur if x[1] != r[1]] + [r]
            u = ubar(fac, new, False)
            if u is None: continue
            z = zfloat(u, n)
            if z > best + 1e-12: cur, best, improved = new, z, True
    return cur, best

def certify(fac, rules):
    u = ubar(fac, rules, True); P = Zpoly(u, len(fac)); z = ev(P, Fr(1))
    return z, (z > 0 and positive_on_01(P))

def bff_rules(fac, T):
    return [(0, frozenset([0, i])) for i in T]

if __name__ == '__main__':
    for n in map(int, sys.argv[1:]):
        fac = fac_of(n); m = len(fac)
        # consistency: BFF II full-T rules reproduce shearer_slab.weights(fac,'II')
        from shearer_slab import weights
        assert ubar(fac, bff_rules(fac, range(1, m))) == weights(fac, 'II')
        rules, zf = search(fac, start=bff_rules(fac, range(2, m)))
        z, ok = certify(fac, rules)
        desc = sorted(('%d:{%s}' % (fac[a][0], ','.join(str(fac[i][0]) for i in sorted(S))) for a, S in rules))
        print(n, 'Z=%.6f' % float(z), 'REGION-OK' if ok else 'fail', len(rules), 'rules', ' '.join(desc))
