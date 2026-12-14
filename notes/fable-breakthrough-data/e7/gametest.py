"""Brute-force test of the leaf rules of Theorem D (the Proposition of section 1.3) on random two-fibre games.

A game: a small product space (sizes q_i), a base load in the Shearer region (the same in both fibres), and a list of
undecided classes (index set, blocks).  The tree procedure of the note (rule (T) with exact integers, rule (A),
branching) returns True iff it proves "every assignment of the classes to the two fibres leaves a fibre in the
Shearer region".  Brute force enumerates all 2^n assignments and tests membership exactly (incremental test (R4)).
Soundness: tree True  ==>  brute force True.  (Here the tree is exhaustive, so the two must agree exactly.)
Independent of bb2.c / thmD.py except for the recursion computeG, which is re-implemented below."""
import random, itertools, sys

def computeG(alpha, q, k):
    full = (1 << k) - 1
    G = [0] * (full + 1); G[0] = 1
    for S in range(1, full + 1):
        lo = S & -S; i = lo.bit_length() - 1; rest = S ^ lo
        v = (q[i] - alpha[lo]) * G[rest]
        J = rest
        while J:
            a = alpha[J | lo]
            if a: v -= a * G[S ^ (J | lo)]
            J = (J - 1) & rest
        G[S] = v
    return G

def in_region(alpha, q, k):
    full = (1 << k) - 1
    al = [0] * (full + 1)
    for B in range(1, full + 1):
        if alpha[B]:
            al[B] = alpha[B]
            if computeG(al, q, k)[full] <= 0: return False
    return True

def tree(a1, a2, und, q, k, stats, b=48):
    """und: list of (B, blocks) still undecided."""
    stats['nodes'] += 1
    full = (1 << k) - 1
    r1, r2 = in_region(a1, q, k), in_region(a2, q, k)
    if not r1 and not r2: return False
    if r1 != r2:
        al = list(a1 if r1 else a2)
        for B, x in und: al[B] += x
        stats['A'] += 1
        return in_region(al, q, k)
    G1, G2 = computeG(a1, q, k), computeG(a2, q, k)
    U = {}
    for B, x in und: U[B] = U.get(B, 0) + x
    for a in range(b + 1):
        lhs = sum(x * max(a * G1[full ^ B], (b - a) * G2[full ^ B]) for B, x in U.items())
        if lhs < a * G1[full] + (b - a) * G2[full]:
            stats['T'] += 1
            return True
    if not und:            # cannot happen: with U empty the test reads 0 < a F1 + (b-a) F2
        raise AssertionError
    (B, x), rest = und[0], und[1:]
    a1[B] += x
    ok = tree(a1, a2, rest, q, k, stats, b)
    a1[B] -= x
    if not ok: return False
    a2[B] += x
    ok = tree(a1, a2, rest, q, k, stats, b)
    a2[B] -= x
    return ok

def brute(base, und, q, k):
    n = len(und)
    for mask in range(1 << n):
        a1, a2 = list(base), list(base)
        for j, (B, x) in enumerate(und):
            (a1 if mask >> j & 1 else a2)[B] += x
        if not in_region(a1, q, k) and not in_region(a2, q, k): return False
    return True

random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 2026)
DIV = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [2, 3, 4, 6]
games = agree = mism = deep = truecnt = 0
hist = {}
while games < 4000:
    k = random.choice([2, 3, 3, 4])
    q = [random.choice([5, 6, 7, 8, 9, 11, 12, 16]) for _ in range(k)]
    full = (1 << k) - 1
    base = [0] * (full + 1)
    for _ in range(random.randint(0, 4)):
        B = random.randint(1, full)
        vol = 1
        for i in range(k):
            if B >> i & 1: vol *= q[i]
        base[B] += random.randint(1, max(1, vol // 6))
    if not in_region(base, q, k): continue
    n = random.randint(2, 9)
    und = []
    for _ in range(n):
        B = random.randint(1, full)
        vol = 1
        for i in range(k):
            if B >> i & 1: vol *= q[i]
        und.append((B, random.randint(1, max(1, vol // random.choice(DIV)))))
    stats = dict(nodes=0, T=0, A=0)
    t = tree(list(base), list(base), list(und), q, k, stats)
    bf = brute(base, und, q, k)
    games += 1
    if t == bf: agree += 1
    else:
        mism += 1
        print('MISMATCH', q, base, und, t, bf)
    if t: truecnt += 1
    if t and stats['nodes'] >= 3: deep += 1
    hist[min(stats['nodes'], 50)] = hist.get(min(stats['nodes'], 50), 0) + 1
print(f"games {games}: tree verdict = brute force in {agree}, mismatches {mism}; "
      f"certified {truecnt} (of which {deep} needed branching)")
print("node-count histogram (capped at 50):", sorted(hist.items()))
