# Generalised type-ad solutions with the prime 17 kept as a coefficient and R free (R = 17^(j-1) is the real case):
#   x + tau*y = 17 s R,  4 d1 x y = 17 R^2 + D,  D | x + y,  a1 = (x+y)/D,  17 ∤ a1 d1,
#   and the centre conditions -f = tau, -tau h = 1 (mod 17R) with f = 4a1d1 x - 1, h = 4a1d1 y - 1
#   (automatic when R is a power of 17; in general they say D | c + R and D | c~ + tau R).
# Enumerated through the (c, c~) reduction of notes/xi5-ad.md §1 (with p -> 17, rho -> R).
# usage: python3 xi_ad_gen.py tau D1 S RMAX  -> prints one line per solution: d1 s R x y D a1 c ct reg
import sys
from math import isqrt
def gen(tau, D1, S, RMAX, p=17):
    out = []
    for s in range(1, S + 1):
        for d1 in range(1, D1 + 1):
            if d1 % p == 0: continue
            k = 4 * d1 * s * s; B = k * p - 2 * tau
            if B * B <= 4 * tau * tau: continue
            md = 4 * d1 * s
            for R in range(1, RMAX + 1):
                seen = set()
                for reg in 'SL':
                    if reg == 'S':
                        F = lambda c: c * c - B * R * c + tau * tau * R * R; lim = lambda c: k * tau * (c + R)
                        # small root of z^2 - B z + tau^2, times R
                        num = B * R - isqrt(B * B * R * R - 4 * tau * tau * R * R)
                    else:
                        F = lambda c: tau * c * c - B * R * c + tau * R * R; lim = lambda c: k * (c + tau * R)
                        num = (B * R - isqrt(B * B * R * R - 4 * tau * tau * R * R)) // tau
                    c = max(1, num // 2 - 2)
                    g = 0
                    while F(c) >= 0 and g < 8: c += 1; g += 1
                    if F(c) >= 0: continue
                    extra = 0
                    while True:
                        v = F(c)
                        if v >= 0: break
                        if -v > lim(c):
                            extra += 1
                            if extra > 2: break
                            c += 1; continue
                        if reg == 'S':
                            if (-v) % (k * tau) == 0 and (B * R - c) % tau == 0:
                                D = -v // (k * tau); ct = (B * R - c) // tau; cc = c
                            else: c += 1; continue
                        else:
                            if (-v) % k == 0:
                                D = -v // k; ct = c; cc = B * R - tau * c
                            else: c += 1; continue
                        if (cc + tau * R) % md == 0 and (ct + R) % md == 0:
                            x = (cc + tau * R) // md; y = (ct + R) // md
                            if x >= 1 and y >= 1 and 4 * d1 * x * y == p * R * R + D and (x + y) % D == 0 and (cc + R) % D == 0 and (ct + tau * R) % D == 0:
                                a1 = (x + y) // D
                                if a1 % p and (x, y, d1) not in seen:
                                    seen.add((x, y, d1)); out.append((d1, s, R, x, y, D, a1, cc, ct, reg))
                        c += 1
    return out
if __name__ == '__main__':
    tau, D1, S, RMAX = map(int, sys.argv[1:5])
    for t in gen(tau, D1, S, RMAX): print(*t)
