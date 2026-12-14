"""Independent exact checker for LIMIT-mode Theorem D certificates (bbL.c -emit): every exponent infinite.

Primes 3 = hub, p_1..p_{k-1}; caps a (hub' depth) and s_i decide which classes are 'real'.  Scaled units:
q'_0 = 2*3^a, q'_i = (p_i - 1) p_i^{s_i};  a real class with hub' depth j (0..a) and exponents t_i <= s_i on K has index
set B = K (+ hub' if j >= 1) and  [2*3^(a-j) if j >= 1] * prod_{i in K} (p_i - 1) p_i^{s_i - t_i}  scaled blocks.
Tails (all classes with some exponent above its cap), per index set, as upper bounds on their total weight:
   K nonempty, hub' not in it : tail(K) = prod p_i^{s_i} - prod (p_i^{s_i} - 1)     (once in the base, once splittable)
   {hub'} + K (K may be empty): 3^a prod p_i^{s_i} - (3^a - 1) prod (p_i^{s_i} - 1)  (splittable)
The tree is given in preorder:  'B c' = branch on the real class c (fibre-1 subtree, then fibre-2 subtree),
'T a b' = theta leaf, 'A1'/'A2' = one-fibre leaf.  U = undecided blocks per index set (real undecided + tails).
  T a b : both fibres in the region,  sum_B U_B max(a G1[V\\B], (b-a) G2[V\\B]) < a F1 + (b-a) F2
  A1/A2 : that fibre is in the region and stays there when all of U is added (one index set at a time).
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
    assert head[0] == 'N' and head[-1] == 'limit'
    nums = [int(x) for x in head[1:-1]]
    fac = [(nums[i], nums[i + 1]) for i in range(0, len(nums), 2)]
    assert fac[0][0] == 3
    k = len(fac)
    a_cap = fac[0][1]
    ps = [p for p, s in fac[1:]]
    ss = [s for p, s in fac[1:]]
    q = [2 * 3 ** a_cap] + [(p - 1) * p ** s for p, s in fac[1:]]
    full = (1 << k) - 1
    base_tot = [0] * (full + 1)
    split = {}
    for e in itertools.product(*[range(s + 1) for s in ss]):
        mask, blk = 0, 1
        for j, x in enumerate(e):
            if x:
                mask |= 1 << (j + 1)
                blk *= (ps[j] - 1) * ps[j] ** (ss[j] - x)
        if mask:
            base_tot[mask] += blk
        for t in range(1, a_cap + 2):
            if t == 1 and not mask:
                continue
            split[(t,) + e] = (mask | (1 if t >= 2 else 0), blk * (2 * 3 ** (a_cap - (t - 1)) if t >= 2 else 1))
    U = [0] * (full + 1)
    for mk, b in split.values():
        U[mk] += b
    # tails
    p3 = 3 ** a_cap
    for K in range(0, full + 1, 2):
        tot = real = 1
        for j in range(k - 1):
            if K >> (j + 1) & 1:
                tot *= ps[j] ** ss[j]
                real *= ps[j] ** ss[j] - 1
        if K:
            base_tot[K] += tot - real
            U[K] += tot - real
        U[K | 1] += p3 * tot - (p3 - 1) * real
    # sanity: totals equal the full infinite weights
    for K in range(2, full + 1, 2):
        tot = 1
        for j in range(k - 1):
            if K >> (j + 1) & 1:
                tot *= ps[j] ** ss[j]
        assert base_tot[K] == tot and U[K] == tot and U[K | 1] == p3 * tot
    assert U[1] == p3
    # base in the region (one index set at a time)
    al = [0] * (full + 1)
    for B in range(1, full + 1):
        if base_tot[B]:
            al[B] = base_tot[B]
            assert computeG(al, q, k)[full] > 0, 'base not in region'
    G0 = computeG(al, q, k)
    cls = {}
    toks = []
    for line in f:
        w = line.split()
        if w[0] == 'C':
            cls[int(w[1])] = tuple(int(x) for x in w[2:2 + k])
        else:
            toks.append(w)
    assert sorted(cls.values()) == sorted(split.keys()), 'class list mismatch'
    cm = {c: split[cls[c]] for c in cls}
    pos = [0]
    stats = dict(T=0, A=0, nodes=0, maxdepth=0)
    sys.setrecursionlimit(100000)
    used = set()

    def verify(a1, a2, G1, G2, depth):
        stats['nodes'] += 1
        if depth > stats['maxdepth']:
            stats['maxdepth'] = depth
        w = toks[pos[0]]
        pos[0] += 1
        if w[0] == 'T':
            a, b = int(w[1]), int(w[2])
            assert G1 is not None and G2 is not None and 0 <= a <= b and b > 0
            lhs = 0
            for B in range(1, full + 1):
                if U[B]:
                    x = a * G1[full ^ B]
                    y = (b - a) * G2[full ^ B]
                    lhs += U[B] * (x if x > y else y)
            assert lhs < a * G1[full] + (b - a) * G2[full], 'theta test fails'
            stats['T'] += 1
            return
        if w[0] in ('A1', 'A2'):
            src, G = (a1, G1) if w[0] == 'A1' else (a2, G2)
            assert G is not None
            al = list(src)
            for B in range(1, full + 1):
                if U[B]:
                    al[B] += U[B]
                    assert computeG(al, q, k)[full] > 0, 'surviving fibre leaves the region'
            stats['A'] += 1
            return
        assert w[0] == 'B'
        c = int(w[1])
        assert c in cm and c not in used
        mk, bl = cm[c]
        used.add(c)
        U[mk] -= bl
        assert U[mk] >= 0
        if G1 is not None:
            a1[mk] += bl
            g = computeG(a1, q, k)
            verify(a1, a2, g if g[full] > 0 else None, G2, depth + 1)
            a1[mk] -= bl
        else:
            verify(a1, a2, None, G2, depth + 1)
        if G2 is not None:
            a2[mk] += bl
            g = computeG(a2, q, k)
            verify(a1, a2, G1, g if g[full] > 0 else None, depth + 1)
            a2[mk] -= bl
        else:
            verify(a1, a2, G1, None, depth + 1)
        U[mk] += bl
        used.discard(c)

    verify(list(al), list(al), G0, G0, 0)
    assert pos[0] == len(toks), 'extra tokens'
    print(f"limit system for primes {[3] + ps} (caps {[a_cap] + ss}): certificate VERIFIED  ({stats['T']} theta leaves, "
          f"{stats['A']} one-fibre leaves, {stats['nodes']} nodes, depth {stats['maxdepth']}, {len(cls)} real classes, "
          f"{time.time() - t0:.0f}s)", flush=True)


if __name__ == '__main__':
    for p in sys.argv[1:]:
        main(p)
