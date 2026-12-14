"""Independent exact checker for Theorem D certificates WITH enlargements (bb3.c -emit).

In a fibre, a splittable class with index set B and fibre exponents t_i may be replaced by the superset class that
keeps only the coordinates T (nonempty subset of B): blocks_T = prod_{i in T} q_i / p_i^{t_i}, index set T.
The tree is in preorder: 'B c T1 T2' = branch on class c (fibre 1 with enlargement T1, then fibre 2 with T2).  Leaves:
  T a b            : both fibres in the region and
                     sum over undecided classes of max(a*c1, (b-a)*c2) < a*F1 + (b-a)*F2,
                     c_v = min over T of blocks_T * G_v[V \\ T]           (recomputed here)
  A1/A2 ... | c:T  : fibre 1/2 is in the region and stays there when the undecided classes are added in the listed
                     order with the listed enlargements (F > 0 after every step).
The leaves must form a complete binary decision tree.  Integers are exact (Python ints; numpy int64 only where
the products are < 2^62, which is asserted).
"""
import sys, itertools, time
import numpy as np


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


def main(path):
    t0 = time.time()
    f = open(path)
    head = f.readline().split()
    assert head[0] == 'N' and head[-1] == 'enlarge'
    i = 1
    fac = []
    while head[i] != 'minmod':
        fac.append((int(head[i]), int(head[i + 1])))
        i += 2
    assert int(head[i + 1]) == 2 and fac[0][0] == 3
    k = len(fac)
    s0 = fac[0][1]
    pr = [3] + [p for p, s in fac[1:]]
    q = [3 ** (s0 - 1)] + [p ** s for p, s in fac[1:]]
    full = (1 << k) - 1
    N = 1
    for p, s in fac:
        N *= p ** s
    vol = 1
    for x in q:
        vol *= x
    assert vol * 65536 < 2 ** 62
    base = []
    split = {}
    for e in itertools.product(*[range(s + 1) for _, s in fac[1:]]):
        mask, blk = 0, 1
        for j, x in enumerate(e):
            if x:
                mask |= 1 << (j + 1)
                blk *= q[j + 1] // fac[j + 1][0] ** x
        if mask:
            base.append((mask, blk))
        for t in range(1, s0 + 1):
            if t == 1 and not mask:
                continue
            split[(t,) + e] = (t - 1,) + e          # fibre exponents
    cls = {}
    leaves = []
    for line in f:
        w = line.split()
        if w[0] == 'C':
            cls[int(w[1])] = tuple(int(x) for x in w[2:2 + k])
        else:
            leaves.append(w)
    assert sorted(cls.values()) == sorted(split.keys()), 'class list mismatch'
    ncls = len(cls)
    assert sorted(cls) == list(range(ncls))
    fexp = [split[cls[c]] for c in range(ncls)]
    cmask = [sum(1 << j for j, x in enumerate(fe) if x) for fe in fexp]

    def blocksT(c, T):
        assert T and (T & ~cmask[c]) == 0
        b = 1
        for j in range(k):
            if T >> j & 1:
                b *= q[j] // pr[j] ** fexp[c][j]
        return b

    # option tables for the min-cost computation
    maxopt = max(bin(m).count('1') for m in cmask)
    nopt = (1 << maxopt) - 1
    OI = np.zeros((ncls, nopt), dtype=np.int64)
    OB = np.zeros((ncls, nopt), dtype=np.int64)
    for c in range(ncls):
        B = cmask[c]
        opts = []
        T = B
        while T:
            opts.append((full ^ T, blocksT(c, T)))
            T = (T - 1) & B
        while len(opts) < nopt:
            opts.append(opts[0])
        for j, (ix, b) in enumerate(opts):
            OI[c, j] = ix
            OB[c, j] = b

    def mincosts(G):
        Ga = np.array(G, dtype=np.int64)
        return (OB * Ga[OI]).min(axis=1)

    al = [0] * (full + 1)
    for mk, b in base:
        al[mk] += b
        assert computeG(al, q, k)[full] > 0, 'base not in region'
    pos = [0]
    stats = dict(T=0, A=0, nodes=0, maxdepth=0)
    sys.setrecursionlimit(100000)
    used = set()

    def verify(a1, a2, G1, G2, depth):
        # G1 / G2 = table of the fibre if it is in the region, else None
        stats['nodes'] += 1
        if depth > stats['maxdepth']:
            stats['maxdepth'] = depth
        w = leaves[pos[0]]
        pos[0] += 1
        if w[0] == 'T':
            a, b = int(w[1]), int(w[2])
            assert G1 is not None and G2 is not None and 0 <= a <= b and 0 < b <= 65536
            und = np.array([cc not in used for cc in range(ncls)])
            c1 = mincosts(G1)[und]
            c2 = mincosts(G2)[und]
            assert (c1 >= 0).all() and (c2 >= 0).all() and c1.max(initial=0) <= vol and c2.max(initial=0) <= vol
            m = np.maximum(a * c1, (b - a) * c2)
            lhs = sum(int(x) for x in m.tolist())
            assert lhs < a * G1[full] + (b - a) * G2[full], 'theta test fails'
            stats['T'] += 1
            return
        if w[0] in ('A1', 'A2'):
            src, G = (a1, G1) if w[0] == 'A1' else (a2, G2)
            assert G is not None and w[1] == '|'
            al = list(src)
            seq = [tuple(int(x) for x in t.split(':')) for t in w[2:]]
            assert sorted(cc for cc, T in seq) == sorted(cc for cc in range(ncls) if cc not in used)
            for cc, T in seq:
                al[T] += blocksT(cc, T)
                assert computeG(al, q, k)[full] > 0, 'surviving fibre leaves the region'
            stats['A'] += 1
            return
        assert w[0] == 'B'
        c, T1, T2 = int(w[1]), int(w[2]), int(w[3])
        assert 0 <= c < ncls and c not in used
        used.add(c)
        if G1 is not None:
            b1 = blocksT(c, T1)
            a1[T1] += b1
            g = computeG(a1, q, k)
            verify(a1, a2, g if g[full] > 0 else None, G2, depth + 1)
            a1[T1] -= b1
        else:
            verify(a1, a2, None, G2, depth + 1)
        if G2 is not None:
            b2 = blocksT(c, T2)
            a2[T2] += b2
            g = computeG(a2, q, k)
            verify(a1, a2, G1, g if g[full] > 0 else None, depth + 1)
            a2[T2] -= b2
        else:
            verify(a1, a2, G1, None, depth + 1)
        used.discard(c)

    G0 = computeG(al, q, k)
    verify(list(al), list(al), G0, G0, 0)
    assert pos[0] == len(leaves), 'extra leaves'
    print(f"{N} = {fac}: enlarged certificate VERIFIED  ({stats['T']} theta leaves, {stats['A']} one-fibre leaves, "
          f"{stats['nodes']} nodes, depth {stats['maxdepth']}, {ncls} splittable classes, {time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    for p in sys.argv[1:]:
        main(p)
