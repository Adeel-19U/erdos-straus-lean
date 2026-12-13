"""Brief 133: classify sorted k-tuples of odd primes q_1 < ... < q_k (k = len) by the limit test.
A tuple is EXCLUDED (for all exponents) if prod q/(q-1) < 2 (density) or some rule set R has Z(lam*ubar^inf) > 0 on
[0,1] (exact Fractions + Sturm). Domination: if Q >= P coordinatewise and P is excluded, so is Q (ubar^inf is
coordinatewise nonincreasing in each prime, same R; the density product too).
rec() loops each coordinate upward and stops at the first q whose 'tail' (prefix, q, next primes) is excluded,
so every tuple is either tested or dominates a certified tail. Output: non-excluded tuples (NE), certified
generators (G) with Z(1) and rule set, and open-ended families (prefix, *) when a prefix is itself non-excluded."""
import sys, json, time
from fractions import Fraction as Fr
from families import *
K = int(sys.argv[1]); LIM = int(sys.argv[2]) if len(sys.argv) > 2 else 10**6
def primes_upto(n):
    s = bytearray([1])*(n+1); s[0:2] = b'\0\0'
    for i in range(2, int(n**.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(3, n+1) if s[i]]
PR = primes_upto(20000); nxt = {p: PR[i+1] for i, p in enumerate(PR[:-1])}
pool = []; cache = {}; stats = {'tests': 0, 'search': 0}
def density_ok(T):
    x = Fr(1)
    for q in T: x *= Fr(q, q-1)
    return x < 2
def excluded(T):
    T = tuple(T)
    if T in cache: return cache[T]
    stats['tests'] += 1
    if density_ok(T): cache[T] = ('density', None, None); return cache[T]
    k = len(T); cands = [bff_rules(k), template(list(T))] + [R for R in pool if max((max(S) for _, S in R), default=-1) < k]
    best = max(cands, key=lambda R: score(list(T), R)); zb = score(list(T), best)
    if zb <= 1e-9:
        stats['search'] += 1
        R, zb = search(list(T), [best], seed=len(cache)); best = R
    res = None
    if zb > 1e-9:
        z, ok, P = certify(list(T), best)
        if ok:
            res = ('shearer', z, best)
            if best not in pool: pool.append(best)
    cache[T] = res; return res
def tail(prefix, q, k):
    T = list(prefix) + [q]
    while len(T) < k: T.append(nxt[T[-1]])
    return T
NE, G, OPEN = [], [], []
def rec(prefix, k):
    j = len(prefix)
    if j == k:
        if excluded(prefix) is None: NE.append(tuple(prefix))
        return
    # a non-excluded prefix of size j makes every extension non-excluded (supersets)
    if j >= 1 and j < k and excluded(prefix) is None and len(prefix) == k - 1:
        OPEN.append(tuple(prefix)); return
    q = nxt[prefix[-1]] if prefix else 3
    while True:
        if q > LIM: OPEN.append(tuple(prefix) + ('>%d' % LIM,)); return
        T = tail(prefix, q, k); r = excluded(T)
        if r is not None:
            G.append((tuple(T), r[0], str(r[1]) if r[1] is not None else None,
                      desc(T, r[2]) if r[2] is not None else None)); return
        rec(prefix + [q], k); q = nxt[q]
t0 = time.time(); rec([], K)
print('k =', K, 'tests', stats['tests'], 'searches', stats['search'], '%.0fs' % (time.time()-t0))
print('non-excluded tuples (%d):' % len(NE)); [print('  ', T) for T in NE]
print('open families (prefix non-excluded, any larger last prime) (%d):' % len(OPEN)); [print('  ', T) for T in OPEN]
print('certified generators (%d):' % len(G)); [print('  ', g) for g in G]
json.dump({'k': K, 'NE': NE, 'OPEN': OPEN, 'G': G}, open('tuples_k%d.json' % K, 'w'), indent=0)
