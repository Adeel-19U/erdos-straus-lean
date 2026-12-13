"""Brief 138, exploration (float; guide only): fractional adversary by column generation.
LP: max t  s.t.  w.c >= t (c in bad pool), w.cbar <= 1, w >= 0.  t > 1 at convergence means no distribution of
bad fibres has mean <= cbar (if the oracle is exact); t <= 1 exhibits an adversary (a mix of bad fibres)."""
import sys, numpy as np
from scipy.optimize import linprog
from explore import *

def oracle(S, fam, w, rng, pool_dirs, iters=300):
    dim = len(w); best = None
    def cost(d):
        d = np.maximum(d, 0)
        if d.sum() == 0: return np.inf, None
        t = thresh(S, d, fam)
        c = t * d * 1.0000001
        return w @ c, c
    starts = list(pool_dirs) + [np.eye(dim)[k] for k in range(dim)]
    scored = sorted(((cost(d)[0], i) for i, d in enumerate(starts)))[:6]
    for _, i in scored:
        d = starts[i].copy(); f, c = cost(d)
        step = 0.5
        for it in range(iters):
            k = rng.integers(dim)
            d2 = d.copy()
            d2[k] = d2[k] * (1 + step * rng.standard_normal()) + (abs(rng.standard_normal()) * d.max() * 0.05 if rng.random() < .3 else 0)
            f2, c2 = cost(d2)
            if f2 < f: d, f, c = d2, f2, c2
        if best is None or f < best[0]: best = (f, c, d)
    return best

if __name__ == '__main__':
    n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); rounds = int(sys.argv[4]) if len(sys.argv) > 4 else 15
    S = setup(n, ch, h); fam = families(S['m'], S['Ks']); cbar = S['abig'] / S['yh']; dim = len(cbar)
    rng = np.random.default_rng(1)
    pool = [thresh(S, cbar, fam) * cbar * 1.0000001]
    for k in range(dim):
        e = np.eye(dim)[k]; pool.append(thresh(S, e, fam) * e * 1.0000001)
    dirs = [cbar.copy()]
    for r in range(rounds):
        A = np.array(pool)
        # variables w (dim), t ; maximize t
        cobj = np.zeros(dim + 1); cobj[-1] = -1
        Aub = np.hstack([-A, np.ones((len(A), 1))]); bub = np.zeros(len(A))
        Aub = np.vstack([Aub, np.append(cbar, 0)]); bub = np.append(bub, 1)
        res = linprog(cobj, A_ub=Aub, b_ub=bub, bounds=[(0, None)] * dim + [(0, 10)], method='highs')
        w = res.x[:dim]; t = res.x[-1]
        f, c, d = oracle(S, fam, w, rng, dirs)
        print(f'round {r}: LP t = {t:.5f}, oracle min w.c over bad = {f:.5f}', flush=True)
        if f >= t - 1e-9: break
        pool.append(c); dirs.append(d)
    np.save(f'colgen_{n}_{h}_w.npy', w)
    top = np.argsort(-w * cbar)[:12]
    print('largest w*cbar contributions:', [(S['Ks'][k], round(w[k]*cbar[k], 4)) for k in top])
