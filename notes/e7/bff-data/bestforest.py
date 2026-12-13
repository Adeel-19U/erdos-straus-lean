"""Brief 105 extension: BFF II with the best forest. The Lemma allows ANY forest on the 2-subsets of {1..n}
whose edges join disjoint pairs; the maximum-weight one (weights u_I1*u_I2 >= 0) is found by Kruskal.
Validity as in bff.md gap G1: neighbour sums <= 1. Exact rationals. A guide, not a proof."""
import sys
from itertools import combinations
from bffcheck import data, u_of, F_fast, psi, parse

def best_edges(fac):
    w, z = data(fac); n = len(fac)
    V = list(combinations(range(1, n+1), 2))
    u = {I: u_of(I, w, z) for I in V}
    cand = sorted(((u[a]*u[b], a, b) for a, b in combinations(V, 2) if not set(a) & set(b)), reverse=True)
    par = {}
    def f(x):
        while par.get(x, x) != x: x = par[x]
        return x
    E = []
    for wt, a, b in cand:
        ra, rb = f(a), f(b)
        if ra != rb: par[ra] = rb; E.append((a, b))
    return E, u

def F_best(fac):
    E, u = best_edges(fac)
    nb = {}
    for a, b in E: nb[a] = nb.get(a, 0) + u[b]; nb[b] = nb.get(b, 0) + u[a]
    ok = max(nb.values()) <= 1
    return F_fast(fac, E), ok

if __name__ == '__main__':
    fn, lo, hi = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    surv = []; bad = 0; t = 0
    for line in open(fn):
        n, fac = parse(line)
        if not (lo <= n < hi): continue
        t += 1
        if psi(fac) < 1: continue
        if len(fac) >= 5:
            F, ok = F_best(fac)
            if not ok: bad += 1
            elif F < 1: continue
        surv.append(n)
    surv.sort()
    print(f"[{lo},{hi}): tested {t}, validity failed {bad}, survivors {len(surv)}; first {surv[:8]}")
