"""Independent checker for Theorem D_Q certificates (cells x mod Q), written from the statement in cells.md.

Exact Python integers.  Loads are kept as dicts {index set (bitmask): blocks}; G[S] is recomputed from scratch with the
least-element recursion (never updated incrementally), and Shearer-region membership is the incremental test (R4):
a cell stays alive while F > 0 after every single added class.

Certificate (preorder):  header "N Q minmod enl", then lines
  B m             branch on the class with modulus m; children = distinct nonempty sets cells(rho) & alive,
                  rho = 0..g-1 ascending, first occurrence; a single child if all are empty
  T v:theta ...   leaf (T_Q) with the listed theta (other cells 0)
  A v             leaf (A): cell v stays in SR with every undecided class added (none fills a cell)
usage: python3 checkQ.py cert.txt
"""
import sys
from math import gcd


def factor(n):
    f, d = [], 2
    while d * d <= n:
        if n % d == 0:
            s = 0
            while n % d == 0:
                n //= d; s += 1
            f.append((d, s))
        d += 1
    if n > 1:
        f.append((n, 1))
    return f


def Gtable(alpha, q):
    k = len(q); full = (1 << k) - 1
    G = [0] * (full + 1); G[0] = 1
    for S in range(1, full + 1):
        lo = S & -S; i = lo.bit_length() - 1; rest = S ^ lo
        v = (q[i] - alpha.get(lo, 0)) * G[rest]
        J = rest
        while J:
            a = alpha.get(J | lo, 0)
            if a:
                v -= a * G[S ^ (J | lo)]
            J = (J - 1) & rest
        G[S] = v
    return G


def main(fn):
    lines = open(fn).read().split('\n')
    hdr = lines[0].split()
    N, Q, minmod, enl = int(hdr[1]), int(hdr[3]), int(hdr[5]), int(hdr[7])
    sym = int(hdr[9]) if len(hdr) > 9 else 0
    # symmetry group fixing 0 mod p for all p | Q, acting on Z/Q: c -> u c + t, u a unit, rad(Q) | t
    rad = 1
    for p, s in factor(Q):
        rad *= p
    group = [(u, t) for u in range(1, Q) if gcd(u, Q) == 1 for t in range(0, Q, rad)] if sym else []
    path = []      # (g, rho) of every placed class (fixed primes included; classes with no alive cell excluded)
    fac = factor(N)
    R = []
    for p, s in fac:
        r = 0
        while Q % p ** (r + 1) == 0:
            r += 1
        R.append(r)
    coords = [i for i, (p, s) in enumerate(fac) if s > R[i]]
    q = [fac[i][0] ** (fac[i][1] - R[i]) for i in coords]
    k = len(q); full = (1 << k) - 1
    # classes: every divisor m >= minmod, m > 1
    divs = [1]
    for p, s in fac:
        divs = [d * p ** j for d in divs for j in range(s + 1)]
    base, cls = [], {}
    for m in sorted(divs):
        if m < max(2, minmod):
            continue
        g = gcd(m, Q)
        B, t = 0, {}
        for j, i in enumerate(coords):
            p = fac[i][0]; e = 0; mm = m
            while mm % p == 0:
                mm //= p; e += 1
            if e > R[i]:
                B |= 1 << j; t[j] = e - R[i]
        blk = 1
        for j in t:
            blk *= q[j] // fac[coords[j]][0] ** t[j]
        if g == 1:
            base.append((B, blk))
        else:
            cls[m] = (g, B, t, blk)

    def blkT(t, T):
        b = 1
        for j in range(k):
            if T >> j & 1:
                b *= q[j] // fac[coords[j]][0] ** t[j]
        return b

    def cost(c, G):
        g, B, t, blk = cls[c]
        if B == 0:
            return G[full], 0
        if not enl:
            return blk * G[full ^ B], B
        best, bt = None, 0
        T = B
        while T:
            val = blkT(t, T) * G[full ^ T]
            if best is None or val < best:
                best, bt = val, T
            T = (T - 1) & B
        return best, bt

    # state
    alpha0 = {}
    for B, blk in base:
        alpha0[B] = alpha0.get(B, 0) + blk
        # base classes: check membership incrementally
    a = {}
    for B, blk in base:
        a[B] = a.get(B, 0) + blk
        if Gtable(a, q)[full] <= 0:
            print('base outside SR'); return False
    loads = [dict(alpha0) for _ in range(Q)]
    Gs = [Gtable(alpha0, q)] * Q
    alive = set(range(Q))
    undecided = set(cls)
    stats = {'nodes': 0, 'T': 0, 'A': 0}

    def place(c, rho):
        """returns undo info"""
        g, B, t, blk = cls[c]
        undo = []
        for v in [v for v in alive if v % g == rho]:
            if B == 0:
                undo.append((v, None, None)); alive.discard(v); continue
            if enl:
                _, T = cost(c, Gs[v]); x = blkT(t, T)
            else:
                T, x = B, blk
            old = (dict(loads[v]), Gs[v])
            loads[v][T] = loads[v].get(T, 0) + x
            Gs[v] = Gtable(loads[v], q)
            undo.append((v, old, True))
            if Gs[v][full] <= 0:
                alive.discard(v)
        return undo

    def unplace(undo):
        for v, old, _ in undo:
            if old is not None:
                loads[v], Gs[v] = old
            alive.add(v)

    # fix the class mod p for every prime p | Q at residue 0
    for i, (p, s) in enumerate(fac):
        if R[i] >= 1 and p in cls and p >= minmod:
            place(p, 0); undecided.discard(p); path.append((p, 0))

    pos = [1]

    def node():
        stats['nodes'] += 1
        ln = lines[pos[0]].split(); pos[0] += 1
        if ln[0] == 'T':
            th = {}
            for tok in ln[1:]:
                v, x = tok.split(':')
                if '*2^64+' in x:
                    hi, lo = x.split('*2^64+'); x = int(hi) * 2 ** 64 + int(lo)
                th[int(v)] = int(x)
            assert all(v in alive and x >= 0 for v, x in th.items()), 'theta on a dead cell'
            rhs = sum(x * Gs[v][full] for v, x in th.items())
            lhs = 0
            for c in undecided:
                g = cls[c][0]
                lhs += max(sum(x * cost(c, Gs[v])[0] for v, x in th.items() if v % g == rho) for rho in range(g))
            assert lhs < rhs, 'T-leaf fails'
            stats['T'] += 1
            return
        if ln[0] == 'A':
            v = int(ln[1]); assert v in alive
            ld = dict(loads[v])
            for c in undecided:
                g, B, t, blk = cls[c]
                assert B != 0, 'A-leaf with a filling class'
                ld[B] = ld.get(B, 0) + blk
                assert Gtable(ld, q)[full] > 0, 'A-leaf fails'
            stats['A'] += 1
            return
        assert ln[0] == 'B'
        c = int(ln[1]); assert c in undecided, 'branch on decided class'
        g = cls[c][0]
        undecided.discard(c)
        seen = []
        reps = range(g)
        if sym:
            stab = [(u, t) for (u, t) in group if all((u * r + t) % g2 == r for g2, r in path)]
            reps = [rho for rho in range(g) if all((u * rho + t) % g >= rho for (u, t) in stab)]
        for rho in reps:
            s = frozenset(v for v in alive if v % g == rho)
            if s and s not in seen:
                seen.append(s)
                undo = place(c, rho)
                path.append((g, rho))
                node()
                path.pop()
                unplace(undo)
        if not seen:
            node()
        undecided.add(c)

    sys.setrecursionlimit(100000)
    node()
    assert pos[0] == len(lines) - 1 or all(not x.strip() for x in lines[pos[0]:]), 'trailing lines'
    print(fn, 'N', N, 'Q', Q, 'enl', enl, 'sym', sym, 'VERIFIED', stats)
    return True


if __name__ == '__main__':
    for fn in sys.argv[1:]:
        try:
            main(fn)
        except AssertionError as e:
            print(fn, 'REJECTED', e)
