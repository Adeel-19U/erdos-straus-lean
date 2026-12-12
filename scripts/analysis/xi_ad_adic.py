# 17-adic and mixed-modulus test for the generalised type-ad system (notes/xi5-ad.md §4).
# For each base solution (d1, s, D, c, R) of  Phi(c,R) = c^2 - B R c + tau^2 R^2 + k tau D = 0  (B = 17k - 2tau, k = 4 d1 s^2)
# the automorph M of the form c^2 - B c R + tau^2 R^2 (from X^2 - (B^2 - 4tau^2) Y^2 = 4) maps solutions to solutions with
# the same (d1, s, D).  Along an orbit every side condition is a congruence, periodic in n.  We find the n with
# 17^K | R_n by 17-adic lifting and then, for each N' <= NMAX prime to 17, look for n in that set with all side
# conditions and R_n = 17^i (mod N').  Exact modular arithmetic; no sampling.
# usage: python3 xi_ad_adic.py tau solutions_file K NMAX
import sys
from math import isqrt, gcd
from xi_ad_gen import gen
def pell4(N):
    # least X, Y > 0 with X^2 - N Y^2 = 4 (N > 0 not a square), via the continued fraction of sqrt(N)
    a0 = isqrt(N); assert a0 * a0 != N
    m, d, a = 0, 1, a0; h0, h1 = 1, a0; k0, k1 = 0, 1
    while True:
        for (X2, Y) in ((2 * h1, 2 * k1),):
            if h1 * h1 - N * k1 * k1 == 1: return 2 * h1, 2 * k1
            if h1 * h1 - N * k1 * k1 == 4: return h1, k1
        m = d * a - m; d = (N - m * m) // d; a = (a0 + m) // d
        h0, h1 = h1, a * h1 + h0; k0, k1 = k1, a * k1 + k0
def matmul(A, B, mod=None):
    r = [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
         [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
    if mod: r = [[v % mod for v in row] for row in r]
    return r
def matpow(A, n, mod):
    R = [[1, 0], [0, 1]]; A = [[v % mod for v in row] for row in A]
    while n:
        if n & 1: R = matmul(R, A, mod)
        A = matmul(A, A, mod); n >>= 1
    return R
def apply(A, v, mod=None):
    r = (A[0][0]*v[0]+A[0][1]*v[1], A[1][0]*v[0]+A[1][1]*v[1])
    return (r[0] % mod, r[1] % mod) if mod else r
def order(A, mod):
    # order of A in GL2(Z/mod) (small search, mod moderate)
    I = [[1 % mod, 0], [0, 1 % mod]]; X = [[v % mod for v in row] for row in A]; n = 1
    while X != I:
        X = matmul(X, A, mod); n += 1
        if n > 10**7: return None
    return n
MLIM = 20000
def main():
    tau = int(sys.argv[1]); K = int(sys.argv[3]); NMAX = int(sys.argv[4])
    sols = [tuple(int(v) if v not in 'SL' else v for v in l.split()) for l in open(sys.argv[2]) if l.strip() and not l.startswith('#')]
    found = {}
    orbits = {}
    for (d1, s, R, x, y, D, a1, c, ct, reg) in sols:
        k = 4 * d1 * s * s; B = 17 * k - 2 * tau; Nd = B * B - 4 * tau * tau
        X, Y = pell4(Nd)
        M = [[(X + B * Y) // 2, -tau * tau * Y], [Y, (X - B * Y) // 2]]
        assert (X + B * Y) % 2 == 0 and M[0][0] * M[1][1] - M[0][1] * M[1][0] == 1
        q = lambda v: v[0] * v[0] - B * v[0] * v[1] + tau * tau * v[1] * v[1]
        v0 = (c, R); assert q(v0) == -k * tau * D and q(apply(M, v0)) == q(v0)
        # direction in which R grows with c, R > 0
        v1 = apply(M, v0); Mi = [[M[1][1], -M[0][1]], [-M[1][0], M[0][0]]]; vm = apply(Mi, v0)
        A = M if (v1[0] > 0 and v1[1] > R) else Mi
        key = (d1, s, D)
        orbits.setdefault(key, []).append((v0, A, B, k))
    print(f"tau={tau}: {len(sols)} base solutions, {len(orbits)} (d1,s,D) classes")
    rows = []
    for key, lst in sorted(orbits.items()):
        d1, s, D = key
        for (v0, A, B, k) in lst:
            leg = pow((-d1 * tau * D) % 17, 8, 17)
            # n with 17 | R_n
            o17 = order(A, 17)
            Z1 = [n for n in range(o17) if apply(matpow(A, n, 17), v0, 17)[1] == 0]
            status = f"(-d1 tau D/17)={'+1' if leg == 1 else ('-1' if leg == 16 else '0')} ord17={o17} zeros mod 17: {len(Z1)}"
            if not Z1:
                rows.append((key, v0, status, None)); continue
            # lift: classes n mod o17*17^(K'-1) with 17^K' | R_n
            cls = [(n, o17) for n in Z1]
            ok = True
            for Kp in range(2, K + 1):
                modK = 17 ** Kp; new = []
                for (n, L) in cls:
                    for i in range(17):
                        m = n + i * L
                        if apply(matpow(A, m, modK), v0, modK)[1] == 0: new.append((m, L * 17))
                cls = new
                if not cls: ok = False; break
            rows.append((key, v0, status + f"; 17^{Kp if not ok else K} classes: {len(cls)}", cls if ok else None))
    good = []
    for key, v0, status, cls in rows:
        print(key, 'base', v0, status)
        if cls: good.append((key, v0, cls))
    if not good:
        print("no orbit with 17^%d | R" % K); return
    # mixed moduli
    print(f"\norbits with a 17-adic zero (17^{K} | R on the class): {len(good)}")
    res = {}
    for Np in range(1, NMAX + 1):
        if Np % 17 == 0: continue
        pw = set(); z = 1 % Np
        for _ in range(Np + 1): pw.add(z); z = z * 17 % Np
        hit = None
        for key, v0, cls in good:
            d1, s, D = key
            k = 4 * d1 * s * s; B = 17 * k - 2 * tau; md = 4 * d1 * s
            for (n0, L) in cls:
                big = 17 ** (K + 1) * md * tau * 17 * D * Np
                A = None
                for (kk, vv, AA, BB, kk2) in [(key, v0, *[o for o in orbits[key] if o[0] == v0][0][1:])]:
                    A = AA
                step = matpow(A, L, big); v = apply(matpow(A, n0, big), v0, big)
                for m in range(MLIM):
                    c, R = v
                    if R % 17 ** K == 0 and (B * R - c) % tau == 0 and (c + tau * R) % md == 0:
                        ct = ((B * R - c) // tau) % (big // tau)
                        if (ct + R) % md: v = apply(step, v, big); continue
                        xr = (c + tau * R) // md; yr = (ct + R) // md
                        # x, y modulo big/(md*tau) at least; check D | c + R, D | c~ + tau R, D | x + y, 17 ∤ (x+y)/D
                        if (c + R) % D == 0 and (ct + tau * R) % D == 0 and (xr + yr) % D == 0 \
                           and ((xr + yr) // D) % 17 != 0 and (R % Np) in pw:
                            hit = (key, v0, n0 + m * L); break
                    v = apply(step, v, big)
                if hit: break
            if hit: break
        res[Np] = hit
    bad = [N for N, h in res.items() if h is None]
    print(f"N' <= {NMAX} prime to 17 with a class element meeting every side condition and R = 17^i (mod N'): "
          f"{len(res) - len(bad)} of {len(res)}; failures: {bad[:40]}")
if __name__ == '__main__': main()
