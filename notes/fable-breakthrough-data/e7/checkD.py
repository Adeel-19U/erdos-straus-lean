"""Independent exact checker for the Theorem D certificates written by bb2.c (-emit).

It re-derives the class list from N, checks that the leaves form a complete binary decision tree over the
assignments of splittable classes to the fibres 1, 2, and re-verifies every leaf with exact integers:
  T a b   : both fibres are in the Shearer region (F > 0 after every single-class addition along the path, starting
            from the base, which is checked class by class) and
            sum_B U_B * max(a*G1[V\\B], (b-a)*G2[V\\B]) < a*F1 + (b-a)*F2,   0 <= a <= b
  A1 / A2 : fibre 1 / 2 is in the region and stays there when ALL undecided classes are added one at a time.
"""
import sys, itertools, time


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
    assert head[0] == 'N'
    i = 1
    fac = []
    while head[i] != 'minmod':
        fac.append((int(head[i]), int(head[i + 1])))
        i += 2
    minmod = int(head[i + 1])
    assert fac[0][0] == 3 and minmod == 2
    k = len(fac)
    s0 = fac[0][1]
    q = [3 ** (s0 - 1)] + [p ** s for p, s in fac[1:]]
    full = (1 << k) - 1
    N = 1
    for p, s in fac:
        N *= p ** s
    # own enumeration of classes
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
            split[(t,) + e] = (mask | (1 if t >= 2 else 0), blk * (q[0] // 3 ** (t - 1) if t >= 2 else 1))
    cls = {}
    leaves = []
    for line in f:
        w = line.split()
        if w[0] == 'C':
            key = tuple(int(x) for x in w[2:2 + k])
            cls[int(w[1])] = key
        else:
            leaves.append(w)
    assert sorted(cls.values()) == sorted(split.keys()), 'class list mismatch'
    ncls = len(cls)
    cmask = {c: split[cls[c]][0] for c in cls}
    cblk = {c: split[cls[c]][1] for c in cls}
    # base in the region
    al = [0] * (full + 1)
    for mk, b in base:
        al[mk] += b
        assert computeG(al, q, k)[full] > 0, 'base not in region'
    Utot = [0] * (full + 1)
    for c in cls:
        Utot[cmask[c]] += cblk[c]
    pos = [0]
    stats = dict(T=0, A=0, nodes=0, maxdepth=0)

    def parse(w):
        typ, a, b, depth = w[0], int(w[1]), int(w[2]), int(w[3])
        pth = [tuple(int(x) for x in t.split(':')) for t in w[4:]]
        assert len(pth) == depth
        return typ, a, b, pth

    sys.setrecursionlimit(10000)

    def verify(prefix, a1, a2, alive1, alive2, U, used):
        stats['nodes'] += 1
        stats['maxdepth'] = max(stats['maxdepth'], len(prefix))
        typ, a, b, pth = parse(leaves[pos[0]])
        assert pth[:len(prefix)] == prefix, 'tree order broken'
        if len(pth) == len(prefix):
            pos[0] += 1
            if typ == 'T':
                assert alive1 and alive2 and 0 <= a <= b and b > 0
                G1 = computeG(a1, q, k)
                G2 = computeG(a2, q, k)
                assert G1[full] > 0 and G2[full] > 0
                lhs = 0
                for B in range(1, full + 1):
                    if U[B]:
                        lhs += U[B] * max(a * G1[full ^ B], (b - a) * G2[full ^ B])
                assert lhs < a * G1[full] + (b - a) * G2[full], 'theta test fails'
                stats['T'] += 1
            else:
                assert typ in ('A1', 'A2')
                assert alive1 if typ == 'A1' else alive2
                al = list(a1 if typ == 'A1' else a2)
                for c in range(ncls):
                    if c not in used:
                        al[cmask[c]] += cblk[c]
                        assert computeG(al, q, k)[full] > 0, 'surviving fibre leaves the region'
                stats['A'] += 1
            return
        c, fib = pth[len(prefix)]
        assert fib == 1 and c not in used
        mk, bl = cmask[c], cblk[c]
        U[mk] -= bl
        used.add(c)
        # fibre 1
        a1[mk] += bl
        al1 = alive1 and computeG(a1, q, k)[full] > 0
        verify(prefix + [(c, 1)], a1, a2, al1, alive2, U, used)
        a1[mk] -= bl
        # fibre 2
        a2[mk] += bl
        al2 = alive2 and computeG(a2, q, k)[full] > 0
        verify(prefix + [(c, 2)], a1, a2, alive1, al2, U, used)
        a2[mk] -= bl
        used.discard(c)
        U[mk] += bl

    verify([], list(al), list(al), True, True, list(Utot), set())
    assert pos[0] == len(leaves), 'extra leaves'
    print(f"{N} = {fac}: certificate VERIFIED  ({stats['T']} theta leaves, {stats['A']} one-fibre leaves, "
          f"{stats['nodes']} nodes, depth {stats['maxdepth']}, {len(cls)} splittable classes, {time.time() - t0:.0f}s)")


if __name__ == '__main__':
    for p in sys.argv[1:]:
        main(p)
