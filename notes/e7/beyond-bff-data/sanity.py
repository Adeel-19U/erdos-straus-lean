"""Brief 127 sanity checks for the BFF-Shearer bound. uncovered(N) >= prod(y_i) * Z(ubar) (if in region).
(1) compare with exact minU from Brief 97 (945:191, 1575:314, 4725:791 [brute], 105:35, 135:43, 165:63, 189:71,
315:74, 375:157, 495:138, 525:155, 585:170, 693:230, 735:231);
(2) random/greedy choices on small N: actual uncovered must be >= bound."""
import random, sys
from fractions import Fraction as Fr
from math import ceil
from shearer_slab import weights, Zpoly, ev, positive_on_01, fac_of
sys.path.insert(0, '../bff-data')

def ys(fac, mode):
    out = []
    for i, (p, s) in enumerate(fac):
        A = (p**s - 1)//(p - 1)
        out.append(p**s - (A if (i == 0 or mode == 'I') else 2*A))
    return out

def bound(N, mode='II'):
    fac = fac_of(N)
    if len(fac) < 2: return None
    u = weights(fac, mode); P = Zpoly(u, len(fac))
    if not positive_on_01(P): return None
    y = 1
    for v in ys(fac, mode): y *= v
    return y * ev(P, Fr(1))

known = {105:35,135:43,165:63,189:71,315:74,375:157,495:138,525:155,585:170,693:230,735:231,945:191,1575:314,4725:791}
for N, m in known.items():
    for mode in ('II', 'I'):
        b = bound(N, mode)
        s = 'n/a' if b is None else '%.2f' % float(b)
        ok = b is None or b <= m
        print(N, mode, 'bound', s, 'minU', m, 'OK' if ok else '*** VIOLATION ***')

def greedy_uncovered(N, rng):
    divs = [d for d in range(2, N+1) if N % d == 0]
    rng.shuffle(divs)
    U = bytearray([1])*N
    for d in divs:   # greedy: choose class covering the most uncovered
        cnt = [0]*d
        for x in range(N):
            if U[x]: cnt[x % d] += 1
        best = max(range(d), key=lambda r: (cnt[r], rng.random()))
        for x in range(best, N, d): U[x] = 0
    return sum(U)

rng = random.Random(127)
for N in [945, 1575, 3465, 4725, 10395]:
    b = bound(N, 'II')
    worst = min(greedy_uncovered(N, rng) for _ in range(20))
    print(N, 'greedy min uncovered', worst, 'bound', None if b is None else float(b), 'OK' if (b is None or b <= worst) else '*** VIOLATION ***')
