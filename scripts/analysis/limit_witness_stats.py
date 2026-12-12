# Brief 13 §6 (notes/limit-set.md): least-witness statistics against the survivor sets U_j(p).
# Computed data only.
# usage: python3 limit_witness_stats.py lw.txt dumpdir
#   lw.txt:  output of least_witness13.c ("n W" per line)
#   dumpdir: holds limit_set dumps d{p}_0_30.bin (limit_set p 0 3 0 dumpdir/d{p}_0_30.bin) for p = 17..43
import sys, collections
import numpy as np
from sympy import primerange

PS = [17, 19, 23, 29, 31, 37, 41, 43]
PR = list(primerange(3, 400))

def lnr(n):
    for l in PR:
        if pow(n % l, (l - 1) // 2, l) == l - 1: return l
    return 999

def main(fn, dd):
    U = {}
    for p in PS:
        c = np.fromfile(f"{dd}/d{p}_0_30.bin", dtype=np.uint16)
        for j in (1, 2, 3):
            m = (1 << (j + 1)) - 1
            U[p, j] = {u for u in range(p ** j) if pow(u % p, (p - 1) // 2, p) == p - 1 and not c[u] & m}
    rows = [tuple(map(int, l.split())) for l in open(fn)]
    L = {n: lnr(n) for n, _ in rows}
    print(f"{len(rows)} primes; max W = {max(W for _, W in rows)}; W = 0 (no witness found): {sum(1 for _, W in rows if W == 0)}")

    print("\n1. least quadratic non-residue l(n) vs W: l, count, median, mean, max")
    bk = collections.defaultdict(list)
    for n, W in rows: bk[L[n]].append(W)
    for l in sorted(bk):
        v = np.array(bk[l]); print(l, len(v), int(np.median(v)), round(v.mean(), 1), v.max())

    print("\n2. l(n) = p: n mod p in U_1(p) vs covered at level 1 (and n mod p^2 in U_2(p))")
    for p in PS[:6]:
        A = [W for n, W in rows if L[n] == p and n % p in U[p, 1]]
        A2 = [W for n, W in rows if L[n] == p and n % (p * p) in U[p, 2]]
        B = [W for n, W in rows if L[n] == p and n % p not in U[p, 1]]
        print(f"p={p}: U1 {len(A)}, median {np.median(A):.0f}, mean {np.mean(A):.0f} | U2 {len(A2)}, median {np.median(A2):.0f}, "
              f"mean {np.mean(A2):.0f} | covered {len(B)}, median {np.median(B):.0f}, mean {np.mean(B):.0f}")

    print("\n3. l(n) = 17: does n = 1 mod 11 or 13 matter?")
    for name, sel in (("n mod 17 in {5,7}", [(n, W) for n, W in rows if L[n] == 17 and n % 17 in (5, 7)]),
                      ("control, n mod 17 covered", [(n, W) for n, W in rows if L[n] == 17 and n % 17 not in (5, 7)])):
        for q in (11, 13):
            a = [W for n, W in sel if n % q == 1]; b = [W for n, W in sel if n % q != 1]
            print(f"{name}: n = 1 mod {q}: {len(a)}, median {np.median(a):.0f}, mean {np.mean(a):.0f}; else {len(b)}, median {np.median(b):.0f}, mean {np.mean(b):.0f}")

    print("\n4. the bound W(n) >= delta(n) of Proposition 6.1")
    ppw = sorted((l ** k, l) for l in primerange(2, 4000) for k in range(1, 30) if l ** k < 4000)
    def B_excl(n, p):
        for pk, l in ppw:
            if l != p and n % pk != 1: return pk - 1
        return 4000
    def jdepth(n, p):
        j = 0
        for jj in (1, 2, 3):
            if n % p ** jj in U[p, jj]: j = jj
            else: break
        return j
    viol, hist = 0, collections.Counter()
    for n, W in rows:
        d = B_excl(n, 0) + 1
        for p in PS:
            j = jdepth(n, p)
            if j: d = max(d, min(B_excl(n, p) + 1, 4 * p ** (j + 1)))
        hist[d] += 1
        if W and W < d: viol += 1
    print("violations:", viol, "; delta distribution:", dict(sorted(hist.items())))

if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2])
