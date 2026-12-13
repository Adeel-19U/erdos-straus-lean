"""Brief 130 sanity: for small N with exact minU (Brief 97), the Theorem B bound prod(y)*Z(1) (any enlargement phi,
including all per-divisor choices found by opt.c and 200 random ones) must never exceed minU."""
import random, subprocess
from fractions import Fraction as Fr
from thm import *
known = {105:35,135:43,165:63,189:71,315:74,375:157,495:138,525:155,585:170,693:230,735:231,945:191,1575:314,4725:791}
rng = random.Random(7); bad = 0
def lb(fac, ch):
    r = theorem(fac, ch)
    if r is None: return None
    P, ok, y, _ = r
    if not ok: return None
    Y = 1
    for v in y: Y *= v
    return Y * ev(P, Fr(1))
for N, m in known.items():
    fac = fac_of(N); best = None; cands = []
    for s in (1, 2, 3):
        out = subprocess.run(['./opt', str(s), '100000'] + [str(x) for t in fac for x in t], capture_output=True, text=True).stdout
        ch = {}
        for line in out.split('\n'):
            t = line.split()
            if t and t[0] == 'D': ch[tuple(map(int, t[1:-2]))] = int(t[-1])
        cands.append(ch)
    divs = list(divisors(fac))
    for _ in range(200):
        ch = {}
        for e in divs:
            S = supp(e); subs = [T for T in range(1, S+1) if T & S == T]
            if rng.random() < 0.3: ch[e] = rng.choice(subs)
        cands.append(ch)
    cands.append({})
    for ch in cands:
        b = lb(fac, ch)
        if b is not None and (best is None or b > best): best = b
    flag = best is not None and best > m; bad += flag
    print(N, 'max certified lower bound %.2f' % float(best or 0), 'exact minU', m, '*** VIOLATION ***' if flag else 'ok')
print('violations:', bad)
