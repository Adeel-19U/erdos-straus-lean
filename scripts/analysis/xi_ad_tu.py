# Type ad (delta = 1) through (t, u): notes/xi5-ad.md §1.4.  With k = 4 d1 s^2, B = 17k - 2tau, W = 17k + (tau-1)^2:
#   D (tau t^2 - B t u + tau u^2) = -k W,   R = D (t + tau u) / W,
#   4 d1 s | t + u,  4 d1 s | t D + (tau - 1) R,  a1 = (t+u)/(4 d1 s),  17 ∤ a1 d1,
# and R = 17^(j-1) in the real problem (here R is free: the generalised system of §5).
# So D | kW, and for each (d1, s, D) the solutions (t, u) form finitely many orbits of the automorph of
# H = tau t^2 - B t u + tau u^2.  Every side condition is a congruence along an orbit.
# usage: python3 xi_ad_tu.py tau D1 S K N1,N2,...   (or import)
import sys, os
from math import isqrt
D1MIN = int(os.environ.get('D1MIN', '1')); SMIN = int(os.environ.get('SMIN', '1'))
from xi_ad_adic import pell4, matpow, apply, order
def divisors(n):
    ds = [1]; m = n; q = 2
    while q * q <= m:
        e = 0
        while m % q == 0: m //= q; e += 1
        if e: ds = [d * q ** i for d in ds for i in range(e + 1)]
        q += 1
    if m > 1: ds = ds + [d * m for d in ds]
    return sorted(ds)
def tu_orbits(tau, D1, S, XCAP=10**15, UCAP=2*10**6):
    out = []
    for s in range(1, S + 1):
        for d1 in range(1, D1 + 1):
            if d1 % 17 == 0 or s % 17 == 0 or d1 < D1MIN or s < SMIN: continue
            k = 4 * d1 * s * s; B = 17 * k - 2 * tau; W = 17 * k + (tau - 1) ** 2; Nd = B * B - 4 * tau * tau
            if Nd <= 0 or isqrt(Nd) ** 2 == Nd: continue
            X, Y = pell4(Nd)
            if X > XCAP: continue
            M = [[(X + B * Y) // 2, -tau * Y], [tau * Y, (X - B * Y) // 2]]
            Mi = [[M[1][1], -M[0][1]], [-M[1][0], M[0][0]]]
            for D in divisors(k * W):
                n = k * W // D
                Ub = isqrt(4 * tau * n * (X * X // 2 + 2) // (2 * Nd)) + 2
                if Ub > UCAP: Ub = UCAP
                seen = set()
                for u in range(1, Ub + 1):
                    z2 = Nd * u * u - 4 * tau * n
                    if z2 < 0: continue
                    Z = isqrt(z2)
                    if Z * Z != z2: continue
                    for sg in (1, -1):
                        if (B * u + sg * Z) % (2 * tau): continue
                        t = (B * u + sg * Z) // (2 * tau)
                        if t < 1: continue
                        v = (t, u)
                        for A in (M, Mi):
                            w = v
                            while True:
                                y = apply(A, w)
                                if y[0] > 0 and y[1] > 0 and y[0] + y[1] < w[0] + w[1]: w = y
                                else: break
                            if w[0] + w[1] < v[0] + v[1]: v = w
                        if v in seen: continue
                        seen.add(v)
                        y = apply(M, v); A = M if (y[0] > 0 and y[1] > 0 and y[0] + y[1] > v[0] + v[1]) else Mi
                        out.append(dict(d1=d1, s=s, D=D, k=k, B=B, W=W, v=v, A=A))
    return out
def reach_tu(tau, o, K, N, MLIM=20000):
    d1, s, D, k, W, A, v0 = o['d1'], o['s'], o['D'], o['k'], o['W'], o['A'], o['v']
    md = 4 * d1 * s
    # residues of R modulo 17^K * N * (17 md) are needed; R = D (t + tau u)/W, so work modulo W * that
    base = 17 ** (K + 1) * md * N
    big = W * base
    # walk the orbit modulo big until it repeats (or MLIM steps); record R mod N for every element meeting the
    # side conditions with 17 | R, flagged by whether 17^K | R.
    S = set()
    step = matpow(A, 1, big); v = (v0[0] % big, v0[1] % big)
    seen = set()
    for n in range(MLIM):
        if v in seen: break
        seen.add(v)
        tt, uu = v
        val = D * (tt + tau * uu)
        if val % W == 0:
            R = (val // W) % base
            if R % 17 == 0 and (tt + uu) % md == 0 and (tt * D + (tau - 1) * R) % md == 0 and ((tt + uu) // md) % 17:
                S.add((R % N, R % 17 ** K == 0))
        v = apply(step, v, big)
    return S
if __name__ == '__main__':
    tau, D1, S_, K = map(int, sys.argv[1:5]); Ns = [int(x) for x in sys.argv[5].split(',')]
    obs = tu_orbits(tau, D1, S_)
    print(f"tau={tau}: {len(obs)} orbits", flush=True)

def run(tau, D1, S_, K, Ns, MLIM=300000):
    obs = tu_orbits(tau, D1, S_)
    out = {N: set() for N in Ns}; hits = {N: [] for N in Ns}; useful = 0
    for o in obs:
        any_ = False
        for N in Ns:
            pw = set(); z = 1 % N
            for _ in range(N + 1): pw.add(z); z = z * 17 % N
            Sr = reach_tu(tau, o, K, N, MLIM)
            for (r, ok) in Sr:
                if ok:
                    any_ = True; out[N].add(r)
                    if r in pw: hits[N].append((o['d1'], o['s'], o['D'], o['v']))
        useful += any_
    return obs, useful, out, hits
