"""Brief 143 item 3 (float guide): local search over phi for THEOREM F at hub h (not Theorem B).
Score(phi) = (LP value over a pool of integer bad fibres for this phi) - y_h(phi); the pool is the previous pool
filtered (still bad and <= beta under the new phi) + unit killers + one round of greedy pricing.  Lower is better;
a negative score is only a hint: a certificate needs converged CG + exact pricing.  Writes phi_tuned_h<h>.txt."""
import sys, time, itertools, numpy as np
from scipy.optimize import linprog
from cgfast import Eval, greedy, minimal, read_opt
n = int(sys.argv[1]); ch0 = read_opt(sys.argv[2]); h = int(sys.argv[3]); pool0 = np.load(sys.argv[4]); TL = float(sys.argv[5])
rng = np.random.default_rng(int(sys.argv[6]) if len(sys.argv) > 6 else 1)
def score(ch, pool):
    E = Eval(n, ch, h)
    if min(E.y) <= 0: return 1e9, None
    al = E.beta; dim = len(al)
    P = [c for c in pool if (c <= al).all() and not E.good(c)]
    for k in range(dim):
        if al[k] > 0:
            c = np.zeros(dim); c[k] = al[k]
            if not E.good(c): P.append(minimal(E, c, np.ones(dim)))
    for rnd in range(2):
        A = np.array(P).T
        lp = linprog(-np.ones(A.shape[1]), A_ub=A, b_ub=al, bounds=(0, None), method='highs'); w = np.maximum(-lp.ineqlin.marginals, 0)
        if rnd == 1: break
        for r in range(12):
            c = greedy(E, w, rng, 0.5)
            if c is not None and w @ c < 1: P.append(c)
    return -lp.fun - E.y[h], P
fac_len = 7
divs = [e for e in itertools.product(range(5), range(3), range(3), range(2), range(2), range(2), range(2)) if any(e)]
ch = dict(ch0); pool = [pool0[:, j] for j in range(pool0.shape[1])]
best, P = score(ch, pool); pool = P; print('start score', best, flush=True); t0 = time.time(); acc = 0; tries = 0
while time.time() - t0 < TL:
    e = divs[rng.integers(len(divs))]; se = [i for i in range(7) if e[i]]
    if len(se) < 2 or h not in se and rng.random() < 0.5: continue
    sub = [sum(1 << i for i in c) for r in range(1, len(se) + 1) for c in itertools.combinations(se, r)]
    T = int(sub[rng.integers(len(sub))]); old = ch.get(e, sum(1 << i for i in se))
    if T == old: continue
    ch[e] = T; tries += 1
    s, P = score(ch, pool)
    if s < best - 1e-6: best = s; pool = P; acc += 1; print(f'{time.time()-t0:.0f}s accept e={e} T={T} score {s:.4f}', flush=True)
    else: ch[e] = old
with open(f'phi_tuned_h{h}.txt', 'w') as f:
    f.write(f'score {best}\n')
    for e, T in sorted(ch.items()): f.write('D ' + ' '.join(map(str, e)) + f' T {T}\n')
np.save(f'pool_tuned_h{h}.npy', np.array(pool).T)
print('tries', tries, 'accepted', acc, 'final score (poolLP - y_h)', best)
