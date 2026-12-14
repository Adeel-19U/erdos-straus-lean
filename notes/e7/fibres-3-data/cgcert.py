"""Brief 145: column generation for the CG-strengthened adversary LP, with EXACT pricing by certF.check.
Rows: for each coordinate k and t in T_k:  sum_c x_c floor(c_k/t) <= floor(beta_k/t)  (valid for integer packings).
Dual -> F(v) = sum lam_kt floor(v_k/t) (rationalised, normalised).  certF.check either proves F >= 1 on all bad
c <= beta (then F(beta) is an exact upper bound on the integer packing) or returns a bad c with F(c) < 1 (a column).
Usage: cgcert.py n phi h pool.npy TL_total [Q]"""
import sys, time, json, numpy as np
from fractions import Fraction as Fr
from scipy.optimize import linprog
from certF import Ctx, check, Fval
sys.path.insert(0, '../fibres-2-data')
from cgfast import greedy, minimal, read_opt
def rows_for(beta, P, Q):
    lab = []
    for k, b in enumerate(beta):
        if b == 0: continue
        ts = {b // (q + 1) + 1 for q in range(1, b + 1)}     # complete: least t for each value q = floor(b/t)
        lab += [(k, t) for t in sorted(ts)]
    return lab
def solve(beta, P, lab):
    A = np.array(P, float).T
    M = np.array([np.floor(A[k] / t) for k, t in lab]); r = np.array([b // t for b, t in [(beta[k], t) for k, t in lab]], float)
    lp = linprog(-np.ones(A.shape[1]), A_ub=M, b_ub=r, bounds=(0, None), method='highs')
    return -lp.fun, np.maximum(-lp.ineqlin.marginals, 0), lp.x
if __name__ == '__main__':
    n = int(sys.argv[1]); ch = read_opt(sys.argv[2]); h = int(sys.argv[3]); TLT = float(sys.argv[5])
    Q = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    C = Ctx(n, ch, h); E = C.E; beta = C.beta; yh = C.yh; rng = np.random.default_rng(145)
    A0 = np.load(sys.argv[4]); P = [tuple(int(round(v)) for v in A0[:, j]) for j in range(A0.shape[1])]
    P = [c for c in P if all(a <= b for a, b in zip(c, beta)) and not E.good(np.array(c, float))]
    P = list(dict.fromkeys(P)); t0 = time.time(); it = 0
    E.beta = np.array(beta, float)
    while time.time() - t0 < TLT:
        it += 1
        lab = rows_for(beta, P, Q); V, lam, x = solve(beta, P, lab)
        print(f'it {it} {time.time()-t0:.0f}s pool {len(P)} rows {len(lab)} CG-LP {V:.4f} (y_h {yh})', flush=True)
        if V >= yh: print('CG-LP over pool >= y_h: this cut family cannot certify (float; see exact re-check)'); break
        # heuristic pricing with the linearised weights
        w = np.zeros(C.D)
        for (k, t), l in zip(lab, lam): w[k] += l / t
        new = 0
        for r in range(30):
            c = greedy(E, w, rng, noise=0.3 + 0.7 * (r % 4) / 3)
            if c is None: continue
            c = tuple(int(v) for v in c)
            Fc = sum(l * (c[k] // t) for (k, t), l in zip(lab, lam))
            if Fc < 1 - 1e-7 and c not in P: P.append(c); new += 1
        if new: continue
        # exact pricing
        terms = [(Fr(float(l)).limit_denominator(10**6), {k: 1}, t) for (k, t), l in zip(lab, lam) if l > 1e-12]
        mn = min(Fval(terms, c) for c in P); terms = [(mu / mn, u, t) for mu, u, t in terms]
        ok, Fb, cex, st = check(C, terms, TL=max(60, TLT - (time.time() - t0)))
        print('  exact check:', ok, 'F(beta) =', float(Fb), st, flush=True)
        if ok:
            print('CERTIFIED: integer packing <=', float(Fb), '< y_h =', yh)
            json.dump(dict(n=n, h=h, yh=yh, Fbeta=str(Fb), terms=[(str(mu), u, t) for mu, u, t in terms]),
                      open(f'cert_h{h}.json', 'w'))
            break
        if ok is None: print('check budget exhausted'); break
        for c in cex:
            cm = tuple(int(v) for v in minimal(E, np.array(c, float), w))
            if C.good_exact(cm): cm = c
            P.append(cm); print('  exact pricing column F =', float(Fval(terms, cm)))
    np.save(f'cgpool_h{h}.npy', np.array(P).T)
