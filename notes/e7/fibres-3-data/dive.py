"""Brief 145 (heuristic search; its OUTPUT is re-checked exactly by packcheck.py).
Integer adversary for Theorem F': find as many bad integer fibre vectors as possible with sum <= beta.
Residual diving: column generation (cgfast's heuristic pricing) on the residual budget R, take floor(x_c) copies
of every LP column (at least the largest one), subtract, repeat until the residual LP value is < 1."""
import sys, time, numpy as np
sys.path.insert(0, '../fibres-2-data'); sys.path.insert(0, '../fibres-data')
from scipy.optimize import linprog
from cgfast import Eval, greedy, minimal, read_opt
def cg(E, R, pool, rng, TL, rounds=25):
    E.beta = R; dim = len(R)
    P = [c for c in pool if (c <= R).all()]
    for k in range(dim):
        if R[k] > 0:
            c = np.zeros(dim); c[k] = R[k]
            if not E.good(c): P.append(minimal(E, c, np.ones(dim)))
    if not P: return 0.0, [], []
    seen = set(map(tuple, P)); t0 = time.time(); stall = 0
    while True:
        A = np.array(P).T
        lp = linprog(-np.ones(A.shape[1]), A_ub=A, b_ub=R, bounds=(0, None), method='highs')
        V = -lp.fun; w = np.maximum(-lp.ineqlin.marginals, 0); new = 0
        for r in range(rounds):
            c = greedy(E, w, rng, noise=0.3 + 0.7 * (r % 4) / 3)
            if c is None or not (c <= R).all(): continue
            if w @ c < 1 - 1e-7 and tuple(c) not in seen: P.append(c); seen.add(tuple(c)); new += 1
        stall = stall + 1 if not new else 0
        if stall >= 2 or time.time() - t0 > TL: return V, P, lp.x
if __name__ == '__main__':
    n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); seed = int(sys.argv[4])
    init = sys.argv[5] if len(sys.argv) > 5 else None; TL = float(sys.argv[6]) if len(sys.argv) > 6 else 30
    E = Eval(n, ch, h); beta = E.beta.copy(); yh = E.y[h]; rng = np.random.default_rng(seed)
    pool = []
    if init:
        A0 = np.load(init); pool = [A0[:, j].astype(float) for j in range(A0.shape[1])]
        pool = [c for c in pool if (c <= beta).all() and not E.good(c)]
    R = beta.copy(); chosen = []; t0 = time.time()
    while True:
        V, P, x = cg(E, R, pool, rng, TL)
        pool = P if P else pool
        print(f'{time.time()-t0:.0f}s taken {len(chosen)} residual LP {V:.3f} -> bound {len(chosen)+V:.3f} (y_h={yh})', flush=True)
        if V < 1 - 1e-9: break
        x = np.array(x); took = 0
        order = np.argsort(-x)
        for j in order:
            k = int(np.floor(x[j] + 1e-9))
            for _ in range(k):
                if (P[j] <= R).all(): R = R - P[j]; chosen.append(P[j].copy()); took += 1
        if not took:
            j = order[0]
            if (P[j] <= R).all(): R = R - P[j]; chosen.append(P[j].copy())
            else: break
        if len(chosen) >= yh: break
    print('PACKED', len(chosen), 'y_h', yh)
    np.save(f'pack_h{h}_s{seed}.npy', np.array(chosen).T)
