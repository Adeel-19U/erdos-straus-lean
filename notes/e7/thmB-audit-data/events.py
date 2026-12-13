"""Brief 132: test the intermediate claims of Theorem B on explicit systems (not only on minU).
For N, phi (hypothesis holding) and a system (one class a_m per divisor m>1; random or greedy), compute directly:
  slabs, S_i, sigma_i >= y_i;  #blocks with index set I <= alpha(I);  uncovered points inside S >= |S|*Z(1);
  total uncovered >= prod(y)*Z(1).  Any failure is reported."""
import random, sys, itertools
from fractions import Fraction as Fr
from thmB import factor, divisors, weights, zpoly, ev, phi_id, phi_bff, phi_random, bound, support, vexp

def check(N, fac, phi, cls):
    y, u = weights(N, fac, phi); n = len(fac); mods = [p**s for p, s in fac]
    Zb = ev(zpoly(u), Fr(1)) if u else Fr(1)
    blocks = {}                                     # I -> set of I-coordinate tuples
    for m, a in cls.items():
        pm = phi[m]; I = tuple(sorted(support(pm, fac)))
        # all residues x mod N with x = a mod pm, projected to coordinates I (mod p_i^s_i)
        # coordinate c_i ranges over values = a mod p_i^{v_i(pm)}
        ranges = []
        for i in I:
            p, s = fac[i]; q = p**vexp(pm, p); ranges.append([c for c in range(p**s) if c % q == a % q])
        blocks.setdefault(I, set()).update(itertools.product(*ranges))
    al = {}
    for m in phi:
        I = tuple(sorted(support(phi[m], fac))); b = 1
        for i in I: p, s = fac[i]; b *= p**(s - vexp(phi[m], p))
        al[I] = al.get(I, 0) + b
    ok = all(len(B) <= al[I] for I, B in blocks.items())
    S = [set(range(mods[i])) - {c[0] for c in blocks.get((i,), ())} for i in range(n)]
    ok &= all(len(S[i]) >= y[i] for i in range(n))
    big = [(I, B) for I, B in blocks.items() if len(I) >= 2]
    unc_S = sum(1 for x in itertools.product(*[sorted(s) for s in S])
                if not any(tuple(x[i] for i in I) in B for I, B in big))
    sizeS = 1
    for s in S: sizeS *= len(s)
    ok &= unc_S >= sizeS * Zb
    unc = sum(1 for x in range(N) if not any(x % m == a % m for m, a in cls.items()))
    Y = 1
    for v in y: Y *= v
    ok &= unc >= Y * Zb and unc >= unc_S
    return ok, unc, float(Y * Zb), unc_S, float(sizeS * Zb)

def greedy(N, rng):
    cov = [False] * N; cls = {}
    D = divisors(N); rng.shuffle(D); D.sort(key=lambda d: d)   # small moduli first
    for m in D:
        best = max(range(m), key=lambda a: (sum(1 for x in range(a, N, m) if not cov[x]), rng.random()))
        cls[m] = best
        for x in range(best, N, m): cov[x] = True
    return cls

if __name__ == '__main__':
    rng = random.Random(7); fails = 0; tests = 0
    for N in map(int, sys.argv[1:]):
        fac = factor(N); phis = [phi_id(N)] + [phi_bff(N, fac, h) for h in range(len(fac))]
        phis += [phi_random(N, rng, rng.random()) for _ in range(40)]
        phis = [p for p in phis if bound(N, fac, p, exact=False) is not None][:12]
        worst = None
        for ph in phis:
            for t in range(6):
                cls = greedy(N, rng) if t < 3 else {m: rng.randrange(m) for m in divisors(N)}
                ok, unc, B, uS, BS = check(N, fac, ph, cls); tests += 1; fails += not ok
                if not ok: print('FAIL', N, ph, cls)
                worst = min(worst or 9e9, unc - B)
        print(N, 'phis', len(phis), 'min (uncovered - guarantee) %.2f' % (worst if worst is not None else float('nan')), flush=True)
    print('tests', tests, 'failures', fails)
