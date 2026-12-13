# Brief 68. Usage: python3 scripts/analysis/nonsq_b.py X [zlists.txt]
# Theorem 4 of notes/nonsq-b.md: for the 11 "full" residues r = p/q, if the Jacobi symbol (-pq / N*) = -1,
# where N* is N = q*tau + p with all primes dividing 2pq removed, then a prime l | N* with (-pq/l) = -1 is
# exceptional for tau.  This script, for every tau <= X: evaluates the 11 conditions; for every tau where one
# holds, picks such a prime l, builds the explicit (a, c, d) of the proof, checks Lemma 1's conditions and (*)
# for the tuple (mu, k, a, b, c) in exact integers; checks that no square is ever forced; and prints coverage of
# class B (tau = 1 mod 8, 4 mod 16, 0 mod 16) by the clean corollary and by all 11 forms.
import sys
from math import isqrt
RS = [(1,1),(2,1),(1,2),(4,1),(1,4),(3,1),(1,3),(7,1),(1,7),(15,1),(1,15)]

def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0

def spf_sieve(n):
    from array import array
    s = array('i', range(n + 1))
    for i in range(2, isqrt(n) + 1):
        if s[i] == i:
            for j in range(i * i, n + 1, i):
                if s[j] == j: s[j] = i
    return s

def factor(n, spf):
    f = {}
    while n > 1:
        p = spf[n]; f[p] = f.get(p, 0) + 1; n //= p
    return f

def strip(N, pq):
    for s in (2, 3, 5, 7):
        if (2 * pq) % s == 0:
            while N % s == 0: N //= s
    return N

# (a, b, k) with j = 4abk - 1, keyed by l mod j  (Lemma A: c = (b*l + a)/j, d = (a + c)/b)
ABK = {3: {2: (1,1,1)},
       7: {6: (1,1,2), 5: (2,1,1), 3: (1,2,1)},
       15: {14: (1,1,4), 11: (4,1,1), 13: (2,1,2), 7: (1,2,2)}}

def rep(l, p, q):
    """explicit (a, c, d) for prime l with (-pq/l) = -1, ratio a/c = p/q (mod l)"""
    if (p, q) == (1, 1): return (1, 1, 1)                       # l = 3 (4)
    if (p, q) in ((2, 1), (1, 2)):
        d = 1 if l % 8 == 7 else 3                              # l = 5, 7 (8)
        return (2, 1, d) if p == 2 else (1, 2, d)
    if (p, q) == (4, 1): return (1, (l + 1) // 4, 1)            # l = 3 (4)
    if (p, q) == (1, 4): return ((l + 1) // 4, 1, 1)
    j = max(p, q); a, b, k = ABK[j][l % j]
    c = (b * l + a) // j; d = (a + c) // b
    assert (b * l + a) % j == 0 and (a + c) % b == 0
    return (a, c, d) if p == j else (c, a, d)

def check(t, l, a, c, d):
    """Lemma 1 conditions for Z = l and the (*) tuple; returns the tuple"""
    assert (a + t * c) % l == 0 and (a + c) % d == 0 and (l + d) % (4 * a * c) == 0 and t % l
    mu, k, b = (a + t * c) // l, (l + d) // (4 * a * c), (a + c) // d
    assert 4 * mu * k * a * b * c == mu * a + mu * c + a * b + t * b * c
    return (mu, k, a, b, c)

def forced(t, spf):
    out = []
    for p, q in RS:
        Ns = strip(q * t + p, p * q)
        if Ns > 1 and jacobi(-p * q, Ns) == -1:
            ls = [l for l in factor(Ns, spf) if jacobi(-p * q, l) == -1]
            assert ls, (t, p, q)
            out.append((p, q, ls))
    return out

def clsB(t):
    if t % 8 == 1: return 'B1:1 mod 8'
    if t % 16 == 4: return 'B4:4 mod 16'
    if t % 16 == 0: return 'B0:0 mod 16'
    return None

def clean(t):   # Corollary 5 (stated for class B)
    return t % 3 == 2 or jacobi(t, 7) == -1 or jacobi(t, 15) == -1 or t % 32 == 20

if __name__ == '__main__':
    X = int(sys.argv[1]); spf = spf_sieve(15 * X + 15)
    exc = {}
    if len(sys.argv) > 2:
        for line in open(sys.argv[2]):
            pp = [s.strip() for s in line.split('|')]
            tt = int(pp[0].split()[1]); exc[tt] = set(map(int, pp[2].split()[1:]))
    from collections import Counter
    tot, allf, cl, per = Counter(), Counter(), Counter(), Counter()
    nchecked = 0; left = []
    for t in range(1, X + 1):
        sq = isqrt(t) ** 2 == t
        f = forced(t, spf)
        assert not (sq and f), t                                  # Brief 55: squares never forced
        for p, q, ls in f:
            for l in ls:
                check(t, l, *rep(l, p, q)); nchecked += 1
                if t in exc: assert l in exc[t], (t, l)
        if not sq and clsB(t):
            assert not clean(t) or any((p, q) in ((3,1),(7,1),(15,1),(4,1)) for p, q, _ in f), t
        c = clsB(t)
        if c is None or sq: continue
        tot[c] += 1
        if f: allf[c] += 1
        elif len(left) < 30: left.append(t)
        if clean(t): cl[c] += 1
        for p, q, _ in f: per[(c, p, q)] += 1
    print(f'X = {X}: {nchecked} (tau, l) pairs built and checked against Lemma 1 and (*); no square forced')
    if exc: print('  every named prime for tau <= %d is in the Z-list file' % max(exc))
    T = sum(tot.values())
    for c in sorted(tot):
        print(f'  {c:12s} n={tot[c]:8d}  Cor.5: {cl[c]/tot[c]:.4f}  Thm 4 (11 forms): {allf[c]/tot[c]:.4f}')
    print(f'  {"class B":12s} n={T:8d}  Cor.5: {sum(cl.values())/T:.4f}  Thm 4 (11 forms): {sum(allf.values())/T:.4f}')
    print('  per form (fraction of class B where it fires):',
          {f'{p}/{q}': round(sum(v for (c, pp, qq), v in per.items() if (pp, qq) == (p, q)) / T, 4) for p, q in RS})
    print('  first class-B non-squares not covered:', left)
