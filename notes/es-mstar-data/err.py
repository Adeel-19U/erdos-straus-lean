"""Brief 134 task 4: structure of Err on failures.

For prime e = 3 mod 4, m = (e-1)/2 is odd and (Z/e)^x = {+-1} x G_m (G_m = squares, cyclic of odd order m).
Every character is psi * eta^eps with psi a character of G_m and eta = (./e), and the exact identity is
  S_e = #{d | N : d = -1}           = #{NR divisors d with -d = 1 in G_m}
  M_e = (tau - J_e)/(e - 1)         = #NR / m
  Err_e = S_e - M_e                 = (1/m) sum_{psi != 1} sum_{d NR} psi(-d)
Err_k := contribution of the characters psi of exact order k (k | m, k > 1).
Cells: (p, e, kind) with M_e > 0.  'fail' = S_e = 0 (then Err_e = -M_e); 'ok' = S_e > 0.
Usage: python3 err.py primes.txt EMAX
"""
import sys, math, collections
from sympy import factorint, primerange, divisors, mobius


def cells(p, emax):
    for e in primerange(3, emax + 1):
        if e % 4 != 3:
            continue
        for kind, N in (('II', (p + e) // 4), ('I', (e * p + 1) // 4)):
            if N % e == 0:
                continue
            yield e, kind, N


def analyse(e, N):
    f = factorint(N)
    m = (e - 1) // 2
    leg = lambda x: pow(x % e, m, e)
    res = [1]
    for q, a in f.items():
        res = [r * pow(q, j, e) % e for r in res for j in range(a + 1)]
    NR = [r for r in res if leg(r) == e - 1]
    S = sum(1 for r in res if r == e - 1)
    M = len(NR) / m
    # A_k = #{NR d : -d in the subgroup of index k of G_m}  (-d in it  <=>  (-d)^(m/k) = 1)
    A = {k: sum(1 for r in NR if pow((e - r) % e, m // k, e) == 1) for k in divisors(m)}
    Err = {k: sum(mobius(k // j) * j * A[j] for j in divisors(k)) / m for k in divisors(m) if k > 1}
    nrp = [q for q in f if leg(q) == e - 1]
    big = max(f)
    shape = dict(omega=len(f), Omega=sum(f.values()), tau=len(res), nNRprimes=len(nrp),
                 bigshare=math.log(big) / math.log(N), oneNR1=(len(nrp) == 1 and f[nrp[0]] == 1))
    obs = None  # smallest prime ell | m with no NR divisor d such that -d lies in the index-ell subgroup
    if m > 1:
        for ell in sorted(factorint(m)):
            if A[ell] == 0:
                obs = ell
                break
    return S, M, Err, shape, obs


def main():
    P = [int(x) for x in open(sys.argv[1])]
    EM = int(sys.argv[2])
    rows = []
    for p in P:
        for e, kind, N in cells(p, EM):
            S, M, Err, sh, obs = analyse(e, N)
            if M == 0:
                continue
            rows.append((p, e, kind, S, M, Err, sh, obs))
    F = [r for r in rows if r[3] == 0]
    O = [r for r in rows if r[3] > 0]
    print(f"primes {len(P)}, prime e <= {EM}, cells with M_e > 0: {len(rows)}; failures (S_e = 0): {len(F)}; successes {len(O)}")
    g = lambda G, k: sum(r[6][k] for r in G) / max(1, len(G))
    for name, G in (('fail', F), ('ok', O)):
        if not G:
            continue
        n = len(G)
        print(f"[{name}] n={n}: mean M {sum(r[4] for r in G)/n:.3f}; omega {g(G,'omega'):.2f}; Omega {g(G,'Omega'):.2f}; "
              f"tau {g(G,'tau'):.1f}; #NR primes {g(G,'nNRprimes'):.2f}; one NR prime, to the first power: {g(G,'oneNR1'):.3f}; "
              f"log(largest prime)/log N {g(G,'bigshare'):.3f}")
        if name == 'fail':
            ob = collections.Counter(r[7] for r in G)
            print("   smallest prime ell | (e-1)/2 with an index-ell obstruction (None = none, pure length effect):",
                  dict(sorted(ob.items(), key=lambda x: (x[0] is None, x[0] or 0))))
            tot = collections.Counter()
            for r in G:
                for k, v in r[5].items():
                    tot['k=3' if k == 3 else 'k=5..23' if k <= 23 else 'k>23'] += v
            T = sum(tot.values())
            print("   share of Err (= -M) by character order:", {k: round(v / T, 3) for k, v in sorted(tot.items())})
    print("by M_e bin: failures / cells (Poisson expectation), then shape of fail | ok cells")
    for lo, hi in [(0, 0.1), (0.1, 0.2), (0.2, 0.4), (0.4, 1), (1, 99)]:
        f = [r for r in F if lo < r[4] <= hi]
        o = [r for r in O if lo < r[4] <= hi]
        c = f + o
        if c:
            print(f"  M in ({lo},{hi}]: {len(f)}/{len(c)} (Poisson {sum(math.exp(-r[4]) for r in c):.1f}); "
                  f"fail: NRprimes {g(f,'nNRprimes'):.2f} oneNR1 {g(f,'oneNR1'):.2f} omega {g(f,'omega'):.2f} big {g(f,'bigshare'):.2f} | "
                  f"ok: NRprimes {g(o,'nNRprimes'):.2f} oneNR1 {g(o,'oneNR1'):.2f} omega {g(o,'omega'):.2f} big {g(o,'bigshare'):.2f}")


if __name__ == '__main__':
    main()
