# Brief 13: analysis of limit_set dumps (notes/limit-set.md §3-§4).  Computed data only; no proofs.
# usage: python3 limit_analyse.py single p J dump        survivor sets U_j(p), shares, inversion closure
#        python3 limit_analyse.py pair p q J K dump      survivor pairs (u, v), monotonicity, inversion
import sys
import numpy as np

def load(fn, PJ, QK): return np.fromfile(fn, dtype=np.uint16).reshape(PJ, QK)

def mask(j, k, K): return sum(1 << (a * (K + 1) + b) for a in range(j + 1) for b in range(k + 1))

def nonres(u, p): return pow(u % p, (p - 1) // 2, p) == p - 1

def survivors(c, p, q, j, k, K):
    m = mask(j, k, K)
    return {(u, v) for u in range(p ** j) if nonres(u, p)
            for v in range(q ** k if q else 1) if (k == 0 or v % q) and not c[u, v] & m}

def single(p, J, fn):
    c = load(fn, p ** J, 1)
    prev = None
    for j in range(1, J + 1):
        S = {u for u, _ in survivors(c, p, 0, j, 0, 0)}
        tot = (p - 1) // 2 * p ** (j - 1)
        inv = {pow(u, -1, p ** j) for u in S}
        lifts = len(prev) * p if prev is not None else (p - 1) // 2
        print(f"p={p} level {j}: {len(S)} of {tot} non-residues survive, share {len(S)/tot:.4f}; "
              f"of the {lifts} lifts of level {j-1} survivors, {len(S)} survive ({len(S)/lifts:.4f}); "
              f"closed under u->1/u: {inv == S}")
        if j == 1: print("   U_1 =", sorted(S))
        prev = S

def pair(p, q, J, K, fn):
    c = load(fn, p ** J, q ** K)
    for j in range(1, J + 1):
        for k in range(1, K + 1):
            S = survivors(c, p, q, j, k, K)
            Pj, Qk = p ** j, q ** k
            # single-prime survivors with all moduli prime to p allowed: (u, 1) at level (j, k) is exactly that point
            us = sorted({u for u, _ in S})
            near1 = {(u, v) for (u, v) in S if v % q == 1}
            joint = {(pow(u, -1, Pj), pow(v, -1, Qk)) for u, v in S}
            print(f"(p,q)=({p},{q}) level ({j},{k}): {len(S)} pairs survive; u-projection {len(us)} residues; "
                  f"{len(near1)} with v = 1 mod q; closed under joint inversion: {joint == S} "
                  f"({len(joint & S)} of {len(S)} inverses survive)")
            if j == 1:
                for u in us:
                    vs = sorted(v for uu, v in S if uu == u)
                    print(f"   u={u}: {len(vs)} v's survive" + (f": {vs}" if len(vs) <= 30 else ""))
            # monotonicity: for u with (u, 1) surviving, which lifts of v = 1 mod q^(k-1) survive?
            if k >= 2:
                ones = [u for u in us if (u, 1) in S]
                tot = sur = 0
                for u in ones:
                    for v in range(1, Qk, q ** (k - 1)):
                        tot += 1; sur += (u, v) in S
                print(f"   v = 1 mod q^{k-1}: {sur} of {tot} survive at level ({j},{k}) (u with (u,1) surviving)")
            if k >= 2:   # conditional share: lifts of surviving pairs at (j, k-1)
                Sprev = survivors(c, p, q, j, k - 1, K)
                lifts = sum(q for _ in Sprev)
                kept = sum(1 for (u, v) in S if (u, v % (q ** (k - 1))) in Sprev)
                print(f"   of {lifts} q-lifts of level ({j},{k-1}) survivors, {kept} survive ({kept/max(lifts,1):.4f})")

if __name__ == "__main__":
    a = sys.argv
    if a[1] == "single": single(int(a[2]), int(a[3]), a[4])
    else: pair(int(a[2]), int(a[3]), int(a[4]), int(a[5]), a[6])
