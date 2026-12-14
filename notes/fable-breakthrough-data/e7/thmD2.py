"""Theorem D, general cells: condition on x mod Q for any Q | N (exact integer arithmetic; LP only proposes theta).

N = prod p_i^{s_i}, Q = prod p_i^{r_i}.  Cells = residues mod Q.  A class a (mod m) is alive in the cells
c = a (mod gcd(m,Q)); there it is a class mod m/gcd(m,Q) of Z/(N/Q): index set B = {i : e_i > r_i},
blocks = prod_{i in B} p_i^{(s_i - r_i) - (e_i - r_i)}.  A class with m | Q fills its cells completely.
A covering needs every cell covered, so every cell's load must be outside the Shearer region ('bad').
Node test (alive cells A, loads in the region, F_v = G_v[V] > 0, undecided classes tau with choices rho mod gcd(m,Q)):
    exists theta >= 0 on A:  sum_tau max_rho sum_{v in A, v = rho} theta_v c^v_tau  <  sum_{v in A} theta_v F_v,
    c^v_tau = blocks(tau) * G_v[V \\ B_tau]   (= F_v if B_tau is empty).
Then no completion makes all cells bad (Lemma L in every cell).
"""
import itertools, sys, time
from fractions import Fraction as Fr


def factor(n):
    f = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            s = 0
            while n % d == 0:
                n //= d
                s += 1
            f.append((d, s))
        d += 1 if d == 2 else 2
    if n > 1:
        f.append((n, 1))
    return f


class Cells:
    def __init__(self, N, Q, minmod=2):
        self.fac = factor(N)
        self.N, self.Q = N, Q
        self.r = []
        for p, s in self.fac:
            r = 0
            while Q % p ** (r + 1) == 0:
                r += 1
            assert r <= s
            self.r.append(r)
        assert Q == self.prod(p ** r for (p, s), r in zip(self.fac, self.r))
        # fibre coordinates
        self.cidx = [i for i, ((p, s), r) in enumerate(zip(self.fac, self.r)) if s > r]
        self.k = len(self.cidx)
        self.q = [self.fac[i][0] ** (self.fac[i][1] - self.r[i]) for i in self.cidx]
        self.full = (1 << self.k) - 1
        pos = {i: j for j, i in enumerate(self.cidx)}
        # cells: tuples of residues mod p_i^{r_i}
        self.cells = list(itertools.product(*[range(p ** r) for (p, s), r in zip(self.fac, self.r)]))
        self.base = []        # (mask, blocks)
        self.cls = []         # (mask, blocks, gexp tuple, modulus)
        for e in itertools.product(*[range(s + 1) for p, s in self.fac]):
            if not any(e):
                continue
            m = self.prod(p ** x for (p, s), x in zip(self.fac, e))
            if m < minmod:
                continue
            mask, blk = 0, 1
            for i, x in enumerate(e):
                if x > self.r[i]:
                    j = pos[i]
                    mask |= 1 << j
                    blk *= self.q[j] // self.fac[i][0] ** (x - self.r[i])
            gexp = tuple(min(x, r) for x, r in zip(e, self.r))
            if not any(gexp):
                self.base.append((mask, blk))
            else:
                self.cls.append((mask, blk, gexp, m))

    @staticmethod
    def prod(it):
        r = 1
        for x in it:
            r *= x
        return r

    def compat(self, gexp, rho, cell):
        return all(c % (p ** g) == x for (p, s), g, x, c in zip(self.fac, gexp, rho, cell))

    def choices(self, gexp):
        return itertools.product(*[range(p ** g) for (p, s), g in zip(self.fac, gexp)])


def computeG(alpha, q, k):
    full = (1 << k) - 1
    G = [0] * (full + 1)
    G[0] = 1
    for S in range(1, full + 1):
        lo = S & -S
        i = lo.bit_length() - 1
        rest = S ^ lo
        v = (q[i] - alpha[lo]) * G[rest]
        J = rest
        while J:
            a = alpha[J | lo]
            if a:
                v -= a * G[S ^ (J | lo)]
            J = (J - 1) & rest
        G[S] = v
    return G


def decide(N, Q, minmod=2, maxnodes=20000, verbose=False, tlimit=1e9, fix_primes=True):
    """True = certified (no covering with distinct moduli >= minmod dividing N)."""
    from scipy.optimize import linprog
    C = Cells(N, Q, minmod)
    k, q, full = C.k, C.q, C.full
    nc = len(C.cells)
    t0 = time.time()
    # base
    al = [0] * (full + 1)
    for mk, b in C.base:
        al[mk] += b
        if computeG(al, q, k)[full] <= 0:
            return False, dict(reason='base')
    G0 = computeG(al, q, k)
    alpha = [list(al) for _ in range(nc)]
    Gs = [G0] * nc
    alive = [True] * nc
    ncl = len(C.cls)
    assigned = [False] * ncl
    # precompute compatible cells for each (gexp, rho)
    comp = {}
    for (mk, b, gexp, m) in C.cls:
        if gexp not in comp:
            comp[gexp] = {rho: [v for v, cell in enumerate(C.cells) if C.compat(gexp, rho, cell)] for rho in C.choices(gexp)}
    stats = dict(nodes=0, leaves=0, maxdepth=0, lp=0)
    order = sorted(range(ncl), key=lambda c: -C.cls[c][1])

    def apply(c, rho):
        mk, b, gexp, m = C.cls[c]
        undo = []
        for v in comp[gexp][rho]:
            if not alive[v]:
                continue
            undo.append((v, Gs[v]))
            if mk == 0:
                alive[v] = False
            else:
                alpha[v][mk] += b
                Gs[v] = computeG(alpha[v], q, k)
                if Gs[v][full] <= 0:
                    alive[v] = False
        return undo

    def revert(c, undo):
        mk, b, gexp, m = C.cls[c]
        for v, Gold in undo:
            alive[v] = True
            if mk != 0:
                alpha[v][mk] -= b
            Gs[v] = Gold

    # symmetry: the classes with prime modulus p | Q sit at residue 0 (one translation does this for all primes)
    if fix_primes:
        for c, (mk, b, gexp, m) in enumerate(C.cls):
            if sum(gexp) == 1 and mk == 0:
                rho = tuple(0 for _ in gexp)
                apply(c, rho)
                assigned[c] = True

    def rec(depth):
        stats['nodes'] += 1
        stats['maxdepth'] = max(stats['maxdepth'], depth)
        if stats['nodes'] > maxnodes or time.time() - t0 > tlimit:
            raise TimeoutError
        A = [v for v in range(nc) if alive[v]]
        if not A:
            return False
        und = [c for c in order if not assigned[c]]
        # groups (mask, gexp) -> total blocks
        groups = {}
        for c in und:
            mk, b, gexp, m = C.cls[c]
            groups[(mk, gexp)] = groups.get((mk, gexp), 0) + b
        gl = list(groups.items())
        Aset = set(A)
        aidx = {v: j for j, v in enumerate(A)}
        # LP for theta
        rows = []      # (group index, list of cells)
        for gi, ((mk, gexp), W) in enumerate(gl):
            seen = set()
            for rho, cellsv in comp[gexp].items():
                cv = tuple(v for v in cellsv if v in Aset)
                if cv and cv not in seen:
                    seen.add(cv)
                    rows.append((gi, cv))
        nv, ng = len(A), len(gl)
        Fs = [Gs[v][full] for v in A]
        scale = float(max(Fs))
        theta = None
        if rows:
            import numpy as np
            from scipy.sparse import lil_matrix
            Am = lil_matrix((len(rows), nv + ng))
            for ri, (gi, cv) in enumerate(rows):
                mk = gl[gi][0][0]
                for v in cv:
                    Am[ri, aidx[v]] = float(Gs[v][full ^ mk]) / scale
                Am[ri, nv + gi] = -1.0
            cvec = [-float(F) / scale for F in Fs] + [float(W) for (key, W) in gl]
            Aeq = lil_matrix((1, nv + ng))
            for j in range(nv):
                Aeq[0, j] = 1.0
            res = linprog(cvec, A_ub=Am.tocsr(), b_ub=[0.0] * len(rows), A_eq=Aeq.tocsr(), b_eq=[1.0],
                          bounds=[(0, None)] * (nv + ng), method='highs')
            stats['lp'] += 1
            if res.status == 0:
                theta = [max(0.0, x) for x in res.x[:nv]]
        else:
            theta = [1.0 / nv] * nv
        if theta is not None:
            th = [Fr(x).limit_denominator(1 << 20) for x in theta]
            lhs = 0
            for gi, ((mk, gexp), W) in enumerate(gl):
                best = 0
                for rho, cellsv in comp[gexp].items():
                    val = sum(th[aidx[v]] * Gs[v][full ^ mk] for v in cellsv if v in Aset)
                    if val > best:
                        best = val
                lhs += W * best
            rhs = sum(t * F for t, F in zip(th, Fs))
            if lhs < rhs:
                stats['leaves'] += 1
                return True
        if not und:
            stats['leaves'] += 1
            return True          # everything assigned and some cell is in the region
        # branching class: largest second-best value
        thf = theta if theta is not None else [1.0 / nv] * nv
        bestval, bc = -1.0, None
        seen = set()
        for c in und:
            mk, b, gexp, m = C.cls[c]
            if (mk, gexp) in seen:
                continue
            seen.add((mk, gexp))
            vals = sorted((sum(thf[aidx[v]] * float(Gs[v][full ^ mk]) for v in cellsv if v in Aset)
                           for rho, cellsv in comp[gexp].items()), reverse=True)
            second = vals[1] if len(vals) > 1 else 0.0
            val = b * second / scale
            if val > bestval:
                bestval, bc = val, c
        c = bc
        mk, b, gexp, m = C.cls[c]
        assigned[c] = True
        ok = True
        seen = set()
        any_alive_choice = False
        for rho, cellsv in comp[gexp].items():
            cv = tuple(v for v in cellsv if v in Aset)
            if not cv or cv in seen:
                continue            # wasted choices are dominated; identical alive-cell sets are identical choices
            seen.add(cv)
            any_alive_choice = True
            undo = apply(c, rho)
            r = rec(depth + 1)
            revert(c, undo)
            if not r:
                ok = False
                break
        if not any_alive_choice:
            ok = rec(depth + 1)
        assigned[c] = False
        return ok

    try:
        res = rec(0)
    except TimeoutError:
        res = False
        stats['reason'] = 'limit'
    stats['time'] = round(time.time() - t0, 1)
    stats['cells'] = nc
    stats['classes'] = ncl
    return res, stats


if __name__ == '__main__':
    N = int(sys.argv[1])
    for Qs in sys.argv[2:]:
        Q = int(Qs)
        print(N, 'Q =', Q, decide(N, Q, maxnodes=int(1e6), tlimit=900), flush=True)
