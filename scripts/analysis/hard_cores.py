# Hard cores: for a prime p > 7, H_p is the set of classes r mod 840·p with r mod 840 in Mordell's
# six, r not the square of a unit mod 840·p, and no reason (divisor, Type I/II congruence witness,
# Elsholtz–Tao family) at modulus 840·p, using frontier.has_reason exactly as gen_tree.py would.
# Since Mordell's six are squares of units mod 840, "not a square of a unit mod 840·p" means
# r mod p is 0 or a non-residue; r ≡ 0 (mod p) has the divisor reason, so the candidates are the
# 3(p-1) lifts with r mod p a non-residue.
# Refinement by an extra prime q: a reason at a modulus dividing 840·p carries over to every lift,
# so the core at 840·p·q is found among the q lifts of the classes of H_p, and only witness and
# family moduli divisible by q^(v_q(840p)+1) can be new (passed as `need`).
# Search guide only: everything printed is COMPUTED, nothing is a theorem until Lean checks it.
#   usage: hard_cores.py [PMAX=61] [QS=2,3,5,7,11,13,17] [out.json] [PMIN=11]
# Also reported per p: |H_p| by r mod 840; whether the set {r mod p : r in H_p} is closed under
# s -> 1/s (mod p); whether H_p itself is closed under r -> 1/r (mod 840p); and two chained
# refinements (840p·2·3·5·7, and 840p times the next two primes after p).
import os, sys, json, time
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from frontier import has_reason

EXC = [1, 121, 169, 289, 361, 529]

def primes(lo, hi):
    return [n for n in range(lo, hi + 1) if n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))]

def legendre(a, p):
    a %= p
    if a == 0: return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def vq(n, q):
    v = 0
    while n % q == 0: n //= q; v += 1
    return v

def core(p):
    M = 840 * p
    cand = [840 * t + e for t in range(p) for e in EXC if legendre(840 * t + e, p) == -1]
    vals = np.array(sorted(cand), dtype=np.int64)
    ok = has_reason(M, vals, need=p)
    return len(vals), [int(v) for v, o in zip(vals, ok) if not o]

def refine(Hp, p, q):
    M = 840 * p
    if not Hp: return []
    vals = np.array(sorted(r + M * j for r in Hp for j in range(q)), dtype=np.int64)
    ok = has_reason(M * q, vals, need=q ** (vq(M, q) + 1))
    return [int(v) for v, o in zip(vals, ok) if not o]

INV840 = {1: 1, 121: 361, 361: 121, 169: 169, 289: 529, 529: 289}   # inverses mod 840

def chain(Hp, p, qs):
    """Refine successively by each q in qs; sizes after each step."""
    H, M, out = list(Hp), 840 * p, []
    for q in qs:
        if not H: out.append(0); continue
        vals = np.array(sorted(r + M * j for r in H for j in range(q)), dtype=np.int64)
        ok = has_reason(M * q, vals, need=q ** (vq(M, q) + 1))
        H = [int(v) for v, o in zip(vals, ok) if not o]; M *= q; out.append(len(H))
    return out

def symmetry(H, p):
    S = {r % p for r in H}
    pairs = {(r % 840, r % p) for r in H}
    return (S == {pow(x, -1, p) for x in S},
            pairs == {(INV840[e], pow(x, -1, p)) for e, x in pairs})

if __name__ == "__main__":
    PMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 61
    QS = [int(x) for x in (sys.argv[2] if len(sys.argv) > 2 else "2,3,5,7,11,13").split(",")]
    OUT = sys.argv[3] if len(sys.argv) > 3 else None
    PMIN = int(sys.argv[4]) if len(sys.argv) > 4 else 11
    res = {}
    for p in primes(PMIN, PMAX):
        t = time.time()
        ncand, H = core(p)
        ref = {q: refine(H, p, q) for q in QS if q != p}
        nxt = [q for q in primes(p + 1, 4 * p)][:2]
        sym_s, sym_r = symmetry(H, p)
        res[p] = dict(candidates=ncand, core=H, refined={str(q): v for q, v in ref.items()},
                      by840={str(e): sum(1 for r in H if r % 840 == e) for e in EXC},
                      residues_mod_p=sorted({r % p for r in H}), inv_closed_mod_p=sym_s,
                      inv_closed_mod_840p=sym_r, chain_2357=chain(H, p, [2, 3, 5, 7]),
                      chain_next=dict(primes=nxt, sizes=chain(H, p, nxt)))
        print(f"p={p:3d} cand={ncand:4d} |H|={len(H):3d} " +
              " ".join(f"q{q}:{len(v)}" for q, v in ref.items()) + f" inv_s={sym_s} inv_r={sym_r}"
              f" chain2357={res[p]['chain_2357']} chain{nxt}={res[p]['chain_next']['sizes']}"
              f"  ({time.time() - t:.1f}s)", flush=True)
        print("   H =", H, flush=True)
        if OUT: json.dump(res, open(OUT, "w"), separators=(",", ":"))
