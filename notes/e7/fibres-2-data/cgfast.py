"""Brief 143 item 2 (float guide; the final pool is re-checked exactly by exactcheck.py).
Column generation for the hub-h adversary LP  max sum x  s.t.  sum x_c c <= beta, x >= 0  over integer bad fibres.
Heuristic pricing (randomised greedy descent on min_lam Z, then minimisation).  A pool whose LP value is >= y_h
proves (after exact re-checks) that NO Theorem-F certificate exists for this (n, phi, h).  If pricing finds nothing
below 1, the LP may still be > the pool value: only exact pricing could then certify."""
import sys, time, itertools, numpy as np
from scipy.optimize import linprog
sys.path.insert(0, '../fibres-data')
from thm import fac_of, read_opt, alphas
def setup(n, ch, h):
    fac = fac_of(n); al = alphas(fac, ch); N = len(fac)
    y = [p**s - al.get(1 << i, 0) for i, (p, s) in enumerate(fac)]
    oth = [i for i in range(N) if i != h]; m = len(oth)
    tm = lambda K: sum(1 << oth[k] for k in range(m) if K >> k & 1)
    Ks = list(range(1, 1 << m))
    base = np.array([al.get(tm(K), 0) if bin(K).count('1') >= 2 else 0 for K in Ks], float)
    beta = np.array([al.get(tm(K) | (1 << h), 0) for K in Ks], float)
    return fac, y, oth, m, Ks, base, beta
class Eval:
    def __init__(s, n, ch, h):
        s.fac, s.y, s.oth, s.m, s.Ks, s.base, s.beta = setup(n, ch, h); m = s.m; Ks = s.Ks
        s.M = np.array([[K >> j & 1 for j in range(m)] for K in Ks], float)
        s.big = np.array([bin(K).count('1') >= 2 for K in Ks])
        s.yo = np.array([s.y[i] for i in s.oth], float); s.yh = s.y[s.oth[0] - 1 if False else 0]
        bi = [k for k in range(len(Ks)) if s.big[k]]
        s.P2 = np.array([(a, b) for a, b in itertools.combinations(bi, 2) if Ks[a] & Ks[b] == 0])
        s.P3 = np.array([(a, b, c) for a, b, c in itertools.combinations(bi, 3)
                         if Ks[a] & Ks[b] == 0 and Ks[a] & Ks[c] == 0 and Ks[b] & Ks[c] == 0]).reshape(-1, 3)
        s.slab = [Ks.index(1 << j) for j in range(m)]
    def g(s, c):
        yj = s.yo - c[s.slab]
        if (yj <= 0).any(): return -1.0
        u = np.where(s.big, (s.base + c) / np.exp(s.M @ np.log(yj)), 0.0)
        e1 = u.sum(); e2 = (u[s.P2[:, 0]] * u[s.P2[:, 1]]).sum()
        e3 = (u[s.P3[:, 0]] * u[s.P3[:, 1]] * u[s.P3[:, 2]]).sum() if len(s.P3) else 0.0
        P = np.array([1.0, -e1, e2, -e3]); best = min(1.0, P.sum())
        r = np.roots([3 * P[3], 2 * P[2], P[1]]) if abs(P[3]) > 0 else (np.roots([2 * P[2], P[1]]) if P[2] else [])
        for t in r:
            if abs(t.imag) < 1e-12 and 0 < t.real < 1: best = min(best, np.polyval(P[::-1], t.real))
        return best
    def good(s, c): return s.g(c) > 0
def minimal(E, c, w, rng=None):
    order = list(np.argsort(-(w + 1e-9) * (c > 0)))
    for k in order:
        if c[k] == 0: continue
        lo, hi = 0, int(c[k])
        while lo < hi:
            mid = (lo + hi) // 2; c[k] = mid
            if E.good(c): lo = mid + 1
            else: hi = mid
        c[k] = lo
    return c
def greedy(E, w, rng, noise):
    c = np.zeros(len(E.beta)); al = E.beta; act = [k for k in range(len(al)) if al[k] > 0]
    gc = E.g(c)
    while gc > 0:
        best = None
        for k in act:
            if c[k] >= al[k]: continue
            d = max(1.0, np.ceil(rng.uniform(0.02, 0.25) * al[k])); d = min(d, al[k] - c[k])
            c[k] += d; gn = E.g(c); c[k] -= d
            sc = (gc - gn) / (w[k] * d + 1e-6) * np.exp(noise * rng.normal())
            if best is None or sc > best[0]: best = (sc, k, d, gn)
        if best is None: return None
        _, k, d, gn = best; c[k] += d; gc = gn
    return minimal(E, c, w)
if __name__ == '__main__':
    n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); TL = float(sys.argv[4])
    init = sys.argv[5] if len(sys.argv) > 5 and sys.argv[5] != "-" else None; MARG = float(sys.argv[6]) if len(sys.argv) > 6 else 0.0
    E = Eval(n, ch, h); yh = E.y[h]; al = E.beta; dim = len(al); rng = np.random.default_rng(143)
    pool = []
    if init: A0 = np.load(init); pool = [A0[:, j] for j in range(A0.shape[1]) if not E.good(A0[:, j]) and (A0[:, j] <= al).all()]
    for k in range(dim):
        if al[k] > 0:
            c = np.zeros(dim); c[k] = al[k]
            if not E.good(c): pool.append(minimal(E, c, np.ones(dim)))
    seen = set(map(tuple, pool)); t0 = time.time(); stall = 0
    for it in range(100000):
        A = np.array(pool).T
        lp = linprog(-np.ones(A.shape[1]), A_ub=A, b_ub=al, bounds=(0, None), method='highs')
        V = -lp.fun; w = np.maximum(-lp.ineqlin.marginals, 0)
        new = 0
        for r in range(40):
            c = greedy(E, w, rng, noise=0.3 + 0.7 * (r % 4) / 3)
            if c is None: continue
            if w @ c < 1 - 1e-7 and tuple(c) not in seen: pool.append(c); seen.add(tuple(c)); new += 1
        if it % 5 == 0 or not new: print(f'it {it} {time.time()-t0:.0f}s LP={V:.4f} (y_h={yh}) pool={len(pool)} new={new}', flush=True)
        if V >= yh + MARG: print('LP >= y_h: no Theorem-F certificate (pending exact re-check)'); break
        stall = stall + 1 if not new else 0
        if stall >= 3 or time.time() - t0 > TL: break
    A = np.array(pool).T; np.save(f'pool_h{h}.npy', A); np.save(f'w_h{h}.npy', w)
    print('final pool LP', V, 'y_h', yh)
