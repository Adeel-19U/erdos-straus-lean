#!/usr/bin/env python3
"""Brief 146 falsification harness (own code, written from the statements of section 1 only).

Part 1 (table): for every N of Brief 132's table (falsify_2_400.out) and every prime p | N used as hub,
  (a) HYP: the hypothesis of the generalised Theorem D (hub p, fibres 1..p-1), decided EXACTLY by enumerating
      every assignment sigma when (p-1)^#splittable <= LIM; per sigma, exact Shearer membership by the
      definition (all Z_H > 0) -- not by the incremental test -- when the graph is small, else by (R4);
  (b) TREE: own branch-and-bound with leaf rules (A) and generalised (T) (weights theta_v >= 0:
      sum_c max_v theta_v cost_v(c) < sum_v theta_v F_v), plain and with enlargements (D+).
  A violation = an exclusion claim (HYP true, or TREE certified) on an N with minU = 0 (a covering exists),
  or TREE certified while HYP (computed) is false.
Part 2 (random): Lemma L, Shearer in block form, (R4) vs definition on tiny random product spaces, by brute force.
"""
import sys, random, itertools
from fractions import Fraction
from math import prod

def factor(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

# ---------- block polynomial: from the DEFINITION (sum over sets of disjoint blocks) ----------
def G_def(S, alpha, q):
    """G[S](alpha) = sum over pi (pairwise disjoint nonempty B subset S) (-1)^|pi| prod alpha_B prod_{S \\ U pi} q_i"""
    # recursion on the smallest element of S: either uncovered, or in exactly one block B of pi
    from functools import lru_cache
    @lru_cache(None)
    def g(S):
        if S == 0: return 1
        lo = S & -S; i = lo.bit_length() - 1; rest = S ^ lo
        v = q[i] * g(rest)
        J = rest
        while True:
            B = J | lo
            a = alpha.get(B, 0)
            if a: v -= a * g(rest ^ J)
            if J == 0: break
            J = (J - 1) & rest
        return v
    return g(S)

def Z_all_positive(alpha, q, k):
    """Shearer region by definition: Z_H(w) > 0 for every set H of vertices (vertices = nonempty subsets of V)."""
    verts = [B for B in range(1, 1 << k)]
    w = {B: Fraction(alpha.get(B, 0), prod(q[i] for i in range(k) if B >> i & 1)) for B in verts}
    nz = [B for B in verts if w[B] != 0]   # vertices with w = 0 do not change any Z_H
    n = len(nz)
    if n > 16: return None
    # Z_H = sum over independent I subset H of prod(-w)
    for hm in range(1 << n):
        H = [nz[j] for j in range(n) if hm >> j & 1]
        z = Fraction(0)
        for im in range(1 << len(H)):
            I = [H[j] for j in range(len(H)) if im >> j & 1]
            ok = all((I[a] & I[b]) == 0 for a in range(len(I)) for b in range(a + 1, len(I)))
            if ok: z += prod((-w[B] for B in I), start=Fraction(1))
        if z <= 0: return False
    return True

def in_SR_R4(alpha, q, k):
    full = (1 << k) - 1
    cur = {}
    if G_def(full, cur, q) <= 0: return False
    for B in sorted(alpha):
        if alpha[B] == 0: continue
        cur[B] = alpha[B]
        if G_def(full, cur, q) <= 0: return False
    return True

def in_SR(alpha, q, k, exact_def=False):
    if exact_def:
        r = Z_all_positive(alpha, q, k)
        if r is not None:
            r2 = in_SR_R4(alpha, q, k)
            assert r == r2, ("R4 disagrees with definition", alpha, q)
            return r
    return in_SR_R4(alpha, q, k)

# ---------- generalised Theorem D for hub p ----------
def fibre_system(N, p, minmod=2):
    f = factor(N); s = f[p]
    others = sorted(x for x in f if x != p)
    primes = [p] + others; k = len(primes)
    q = [p ** (s - 1)] + [x ** f[x] for x in others]
    divs = [()]
    for x in others: divs = [d + (e,) for d in divs for e in range(f[x] + 1)]
    def val(t, d): return p ** t * prod(x ** e for x, e in zip(others, d))
    base, split = [], []
    for d in divs:
        if any(d) and val(0, d) >= minmod: base.append((0,) + d)
        for t in range(1, s + 1):
            if t == 1 and not any(d): continue
            if val(t, d) < minmod: continue
            split.append((t - 1,) + d)
    return primes, q, k, base, split

def mask(fe): return sum(1 << i for i, e in enumerate(fe) if e > 0)
def blocks(fe, T, primes, q):
    return prod(q[i] // primes[i] ** fe[i] for i in range(len(q)) if T >> i & 1)

def load_add(al, B, x):
    al = dict(al); al[B] = al.get(B, 0) + x; return al

def hyp_exhaustive(N, p, LIM=1 << 14, enl=False, minmod=2):
    """Decide the hypothesis of Theorem D (hub p) by enumerating all sigma. Returns True/False/None (too big)."""
    primes, q, k, base, split = fibre_system(N, p, minmod)
    nf = p - 1
    if nf ** len(split) > LIM: return None
    b = {}
    for fe in base: b = load_add(b, mask(fe), blocks(fe, mask(fe), primes, q))
    small = (k <= 3)
    for sig in itertools.product(range(nf), repeat=len(split)):
        good = False
        for v in range(nf):
            al = dict(b)
            for fe, sv in zip(split, sig):
                if sv == v: al = load_add(al, mask(fe), blocks(fe, mask(fe), primes, q))
            if in_SR(al, q, k, exact_def=small): good = True; break
            if enl:
                # D+: try enlargements; exhaustive over choices only for tiny cases
                cl = [fe for fe, sv in zip(split, sig) if sv == v]
                bm = [[T for T in range(1, 1 << k) if T & ~mask(fe) == 0] for fe in cl]
                if prod(len(x) for x in bm) > 256: continue
                for ch in itertools.product(*bm):
                    al = dict(b)
                    for fe, T in zip(cl, ch): al = load_add(al, T, blocks(fe, T, primes, q))
                    if in_SR(al, q, k): good = True; break
                if good: break
        if not good: return False
    return True

def tree_search(N, p, enl=False, maxnodes=3000, minmod=2):
    """Own branch and bound; returns 'CERT', 'REFUTED', 'LIMIT'."""
    primes, q, k, base, split = fibre_system(N, p, minmod)
    full = (1 << k) - 1; nf = p - 1
    b = {}
    for fe in base: b = load_add(b, mask(fe), blocks(fe, mask(fe), primes, q))
    if not in_SR(b, q, k): return 'REFUTED'
    cnt = [0]
    def costs(al, fe):
        if not enl: return blocks(fe, mask(fe), primes, q) * G_def(full ^ mask(fe), al, q), mask(fe)
        best = None
        for T in range(1, full + 1):
            if T & ~mask(fe): continue
            c = blocks(fe, T, primes, q) * G_def(full ^ T, al, q)
            if best is None or c < best[0]: best = (c, T)
        return best
    def rec(loads, und):
        cnt[0] += 1
        if cnt[0] > maxnodes: raise TimeoutError
        oks = [in_SR(al, q, k) for al in loads]
        # (A)
        for v in range(nf):
            if not oks[v]: continue
            al = dict(loads[v])
            for fe in und:
                c, T = costs(al, fe) if enl else (0, mask(fe))
                al = load_add(al, T, blocks(fe, T, primes, q))
            if in_SR(al, q, k): return True
        if not any(oks): return False
        Fs = [G_def(full, al, q) for al in loads]
        cs = [[costs(loads[v], fe)[0] if oks[v] else None for v in range(nf)] for fe in und]
        # (T) generalised: theta over fibres in SR; try a few weight vectors
        live = [v for v in range(nf) if oks[v]]
        cands = [{v: 1 for v in live}]
        for v in live: cands.append({v: 1})
        if len(live) == 2:
            for j in range(1, 16): cands.append({live[0]: j, live[1]: 16 - j})
        for th in cands:
            lhs = sum(max(th[v] * c[v] for v in th) for c in cs)
            rhs = sum(th[v] * Fs[v] for v in th)
            if lhs < rhs: return True
        if not und: return False
        # branch on the most contested class
        j = max(range(len(und)), key=lambda j: min(cs[j][v] for v in live))
        fe = und[j]; rest = und[:j] + und[j + 1:]
        for v in range(nf):
            T = costs(loads[v], fe)[1] if enl else mask(fe)
            nl = list(loads); nl[v] = load_add(nl[v], T, blocks(fe, T, primes, q))
            if not rec(nl, rest): return False   # a child failed: return refuted (a sigma with no fibre ok)
        return True
    try:
        return 'CERT' if rec([dict(b) for _ in range(nf)], list(split)) else 'REFUTED'
    except TimeoutError:
        return 'LIMIT'

def part1(path, out):
    rows = []
    for l in open(path):
        t = l.split()
        if len(t) < 4 or t[2] != 'minU': continue
        rows.append((int(t[0]), int(t[3]), t[4]))
    stats = dict(pairs=0, cov_pairs=0, claims=0, viol=0, hypT=0, hypF=0, hypNA=0, cert=0, certE=0, mism=0)
    for N, minu, st in rows:
        for p in sorted(factor(N)):
            if N == p: continue
            stats['pairs'] += 1
            cov = (minu == 0)
            if cov: stats['cov_pairs'] += 1
            h = hyp_exhaustive(N, p)
            tr = tree_search(N, p)
            te = tree_search(N, p, enl=True)
            stats['hypT' if h else 'hypF' if h is False else 'hypNA'] += 1
            claim = (h is True) or tr == 'CERT' or te == 'CERT'
            if claim: stats['claims'] += 1
            if tr == 'CERT': stats['cert'] += 1
            if te == 'CERT': stats['certE'] += 1
            if claim and cov:
                stats['viol'] += 1; print("VIOLATION", N, p, h, tr, te, flush=True)
            if tr == 'CERT' and h is False:
                stats['mism'] += 1; print("TREE/HYP MISMATCH", N, p, flush=True)
            out.write(f"{N} p={p} minU={minu} hyp={h} tree={tr} treeD+={te}\n")
    return stats

# ---------- part 2: random brute force ----------
def part2(seed, ntests):
    rnd = random.Random(seed)
    st = dict(shearer=0, shearer_viol=0, lemL=0, lemL_viol=0, r4=0, r4_mism=0)
    for _ in range(ntests):
        k = rnd.choice([1, 2, 2, 3])
        primes = rnd.sample([2, 3, 5], k) if k <= 3 else None
        sz = [rnd.choice([1, 2]) for _ in range(k)]
        q = [pp ** e for pp, e in zip(primes, sz)]
        Ntot = prod(q)
        # random system of classes: modulus = prod p_i^{e_i}, residue random; as subsets of prod X_i
        ncls = rnd.randint(1, 5)
        cls = []
        for _ in range(ncls):
            ex = [rnd.randint(0, sz[i]) for i in range(k)]
            if not any(ex): ex[rnd.randrange(k)] = 1
            res = [rnd.randrange(primes[i] ** ex[i]) for i in range(k)]
            cls.append((ex, res))
        al = {}
        for ex, res in cls:
            B = mask(ex); al = load_add(al, B, blocks(ex, B, primes, q))
        # (R4) vs definition
        d = Z_all_positive(al, q, k); r = in_SR_R4(al, q, k)
        st['r4'] += 1
        if d is not None and d != r: st['r4_mism'] += 1
        # Shearer block form: if in SR, uncovered >= F
        if r:
            st['shearer'] += 1
            unc = 0
            for x in itertools.product(*[range(qq) for qq in q]):
                if not any(all(x[i] % primes[i] ** ex[i] == res[i] for i in range(k)) for ex, res in cls): unc += 1
            if unc < G_def((1 << k) - 1, al, q): st['shearer_viol'] += 1
            # Lemma L: random additions from u = al
            xs = [(rnd.randrange(1, 1 << k), rnd.randint(0, 3)) for _ in range(rnd.randint(1, 3))]
            full = (1 << k) - 1
            L = G_def(full, al, q) - sum(x * G_def(full ^ B, al, q) for B, x in xs)
            st['lemL'] += 1
            if L > 0:
                al2 = dict(al)
                for B, x in xs: al2 = load_add(al2, B, x)
                d2 = Z_all_positive(al2, q, k)
                ok = (d2 if d2 is not None else in_SR_R4(al2, q, k)) and G_def(full, al2, q) >= L
                if not ok: st['lemL_viol'] += 1
    return st

if __name__ == '__main__':
    which = sys.argv[1]
    if which == 'table':
        with open(sys.argv[3], 'w') as out:
            print(part1(sys.argv[2], out))
    else:
        print(part2(int(sys.argv[2]), int(sys.argv[3])))
