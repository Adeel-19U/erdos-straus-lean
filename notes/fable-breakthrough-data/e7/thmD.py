"""Theorem D (first-digit fibres of a hub prime + tangent certificates), general hub, exact integer arithmetic.
Independent of bb2.c.  Used for the soundness harness on small N and for cross-checking.

decide(N, p, minmod=2, maxnodes=...) -> True  : certified: no system of classes with distinct moduli m | N, m >= minmod,
                                                 covers Z  (proof: Theorem D)
                                         False : not certified (the relaxed adversary wins or node limit)
"""
import itertools, sys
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


def computeG(alpha, q, k):
    """G[S] for all S subset of range(k); alpha: list indexed by mask."""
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


class Problem:
    def __init__(self, N, p, minmod=2):
        fac = factor(N)
        assert any(pp == p for pp, _ in fac)
        s = dict(fac)[p]
        others = [(pp, ss) for pp, ss in fac if pp != p]
        self.N, self.p, self.s = N, p, s
        # fibre coordinates: hub' (if s >= 2) then the others
        self.coords = ([(p, s - 1)] if s >= 2 else []) + others
        self.k = len(self.coords)
        self.q = [pp ** ss for pp, ss in self.coords]
        self.full = (1 << self.k) - 1
        hub = 1 if s >= 2 else 0          # number of hub coordinates in the fibre
        self.base = []                    # (mask, blocks)
        self.split = []                   # (mask, blocks, modulus)
        self.has_p = (p >= minmod)
        for e in itertools.product(*[range(ss + 1) for _, ss in others]):
            dprime = 1
            for (pp, _), x in zip(others, e):
                dprime *= pp ** x
            mask = 0
            blk = 1
            for j, x in enumerate(e):
                if x:
                    mask |= 1 << (j + hub)
                    blk *= self.q[j + hub] // (others[j][0] ** x)
            if dprime > 1 and dprime >= minmod:
                self.base.append((mask, blk))
            for t in range(1, s + 1):
                m = dprime * p ** t
                if m == p or m < minmod:
                    continue
                mk = mask | (1 if t >= 2 else 0)
                b = blk * (self.q[0] // p ** (t - 1) if t >= 2 else 1)
                if mk == 0:
                    raise AssertionError
                self.split.append((mk, b, m))
        # number of live fibres: p - 1 if the class mod p is available, else p
        self.live = p - 1 if self.has_p else p


def in_region_incremental(alpha, q, k, classes):
    """add classes one at a time; True iff F stays > 0 (then the final load is in the Shearer region)."""
    full = (1 << k) - 1
    for mk, b in classes:
        alpha[mk] += b
        if computeG(alpha, q, k)[full] <= 0:
            return False
    return True


def find_theta(Fs, costs, U, alive):
    """search theta on the simplex of alive fibres (heuristic, floats); returns list of Fractions or None"""
    idx = [v for v in range(len(Fs)) if alive[v]]
    cands = []
    tot = sum(1.0 / float(Fs[v]) for v in idx)
    cands.append({v: (1.0 / float(Fs[v])) / tot for v in idx})
    cands.append({v: 1.0 / len(idx) for v in idx})
    tot = sum(float(Fs[v]) for v in idx)
    cands.append({v: float(Fs[v]) / tot for v in idx})
    try:
        from scipy.optimize import linprog
        Bs = [B for B in range(1, len(U)) if U[B] > 0]
        nv, nB = len(idx), len(Bs)
        if nB:
            scale = max(float(Fs[v]) for v in idx)
            c = [-float(Fs[v]) / scale for v in idx] + [float(U[B]) / scale for B in Bs]
            A, bb = [], []
            for jb, B in enumerate(Bs):
                for jv, v in enumerate(idx):
                    row = [0.0] * (nv + nB)
                    row[jv] = float(costs[v][B])
                    row[nv + jb] = -1.0
                    A.append(row)
                    bb.append(0.0)
            Aeq = [[1.0] * nv + [0.0] * nB]
            r = linprog(c, A_ub=A, b_ub=bb, A_eq=Aeq, b_eq=[1.0], bounds=[(0, None)] * (nv + nB), method='highs')
            if r.status == 0:
                cands.insert(0, {v: max(0.0, r.x[j]) for j, v in enumerate(idx)})
    except Exception:
        pass
    for cand in cands:
        th = {v: Fr(cand[v]).limit_denominator(1 << 16) for v in idx}
        lhs = Fr(0)
        for B in range(1, len(U)):
            if U[B] > 0:
                lhs += U[B] * max(th[v] * costs[v][B] for v in idx)
        rhs = sum(th[v] * Fs[v] for v in idx)
        if lhs < rhs:
            return th
    return None


def decide(N, p, minmod=2, maxnodes=200000, stats=None):
    pr = Problem(N, p, minmod)
    k, q, full = pr.k, pr.q, pr.full
    nf = pr.live
    if k == 0:
        # the fibre is a single point: it is covered iff some class is assigned to it; splittable classes: len(split)
        # all nf fibres need at least one class (base classes cover everything if present)
        if pr.base:
            return False
        return len(pr.split) < nf
    alpha0 = [0] * (full + 1)
    if not in_region_incremental(alpha0, q, k, pr.base):
        return False
    alphas = [list(alpha0) for _ in range(nf)]
    G0 = computeG(alpha0, q, k)
    Gs = [G0] * nf
    alive = [True] * nf
    U = [0] * (full + 1)
    for mk, b, m in pr.split:
        U[mk] += b
    order = sorted(range(len(pr.split)), key=lambda c: -pr.split[c][1])
    assigned = [None] * len(pr.split)
    nodes = [0]

    def rec():
        nodes[0] += 1
        if nodes[0] > maxnodes:
            raise TimeoutError
        idx = [v for v in range(nf) if alive[v]]
        if not idx:
            return False
        und = [c for c in order if assigned[c] is None]
        if len(idx) == 1:
            v = idx[0]
            al = list(alphas[v])
            return in_region_incremental(al, q, k, [(pr.split[c][0], pr.split[c][1]) for c in und])
        Fs = [Gs[v][full] for v in range(nf)]
        costs = [[Gs[v][full ^ B] for B in range(full + 1)] if alive[v] else None for v in range(nf)]
        th = find_theta(Fs, costs, U, alive)
        if th is not None:
            return True
        if not und:
            return True
        # branching class: largest "second-best" weighted cost
        best, bc = -1, und[0]
        tot = sum(1.0 / float(Fs[v]) for v in idx)
        w = {v: (1.0 / float(Fs[v])) / tot for v in idx}
        seen = set()
        for c in und:
            mk, b, m = pr.split[c]
            if mk in seen:
                continue
            seen.add(mk)
            vals = sorted((w[v] * float(costs[v][mk]) for v in idx), reverse=True)
            val = b * vals[1]
            if val > best:
                best, bc = val, c
        c = bc
        mk, b, m = pr.split[c]
        U[mk] -= b
        ok = True
        tried_dead = False
        for v in range(nf):
            if not alive[v]:
                if tried_dead:
                    continue          # all dead fibres are equivalent for the adversary (the class is wasted)
                tried_dead = True
                assigned[c] = v
                r = rec()
                assigned[c] = None
                if not r:
                    ok = False
                    break
                continue
            assigned[c] = v
            oldG = Gs[v]
            alphas[v][mk] += b
            Gs[v] = computeG(alphas[v], q, k)
            if Gs[v][full] <= 0:
                alive[v] = False
            r = rec()
            alive[v] = True
            alphas[v][mk] -= b
            Gs[v] = oldG
            assigned[c] = None
            if not r:
                ok = False
                break
        U[mk] += b
        return ok

    try:
        res = rec()
    except TimeoutError:
        res = False
    if stats is not None:
        stats['nodes'] = nodes[0]
    return res


if __name__ == '__main__':
    for arg in sys.argv[1:]:
        N = int(arg)
        for p, s in factor(N):
            st = {}
            print(N, 'hub', p, decide(N, p, stats=st), st)
