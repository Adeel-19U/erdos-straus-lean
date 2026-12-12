# Experiments behind notes/frontier-theory.md (search guides: nothing printed here is a proof).
#   frontier_theory.py points  [B]        listed classes of the 892,371,480 tree with one non-square
#                                         prime, read as points "the class at the primes <= 23, 1 at
#                                         every other prime": which lie in a family class (pairs <= B)
#   frontier_theory.py kset h p q0 q1 [B] K(h, q): square residues s mod q such that (h at 840·p,
#                                         s at q) lies in a family class with modulus supported on
#                                         840·p·q (exponent 1 at p and q), for primes q0 <= q < q1
#   frontier_theory.py parity [trials]    p-adic valuations of the parameters of every family class
#                                         found on random near-square points (the parity rules)
#   frontier_theory.py t1 p0 p1 [B]       level-1 check of the points (u at p, 1 elsewhere) by the
#                                         bounded search of profinite.py (cross-check of frontier_tree.c)
import os, re, sys, random
from collections import Counter, defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from profinite import Point, hits, verify
from sympy import factorint, primerange

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
PR = [2, 3, 5, 7, 11, 13, 17, 19, 23]
PREC = {2: 3, 3: 1, 5: 1, 7: 1, 11: 1, 13: 1, 17: 1, 19: 1, 23: 1}

def qr(r, q): return r % q != 0 and pow(r % q, (q - 1) // 2, q) == 1

def listed(name="Salez7"):
    src = open(os.path.join(ROOT, "ErdosStraus", name, "Base.lean")).read()
    L = []
    for m in re.finditer(r"def \w+Listed\d* : List Nat := \[(.*?)\]", src, re.S):
        L += [int(x) for x in m.group(1).replace("\n", " ").split(",") if x.strip()]
    return L

def cmd_points(B=300):
    L = listed()
    for bp in (11, 13, 17, 19, 23):
        S = [r for r in L if [q for q in PR[4:] if not qr(r, q)] == [bp]]
        unc, fams, top = [], Counter(), Counter()
        for r in S:
            H = hits(Point({l: r for l in PR}, T=1, prec=PREC), B, need=bp, first=True)
            if not H: unc.append(r); continue
            fam, par, m, res = H[0]
            assert verify(fam, par, m, res)
            fams[fam] += 1; top[max(factorint(m))] += 1
        print(f"bad prime {bp}: {len(S)} classes, {len(S) - len(unc)} lie in a family class "
              f"(families {dict(fams)}; largest prime of the modulus {dict(sorted(top.items()))}); "
              f"not found: {len(unc)}, e.g. {unc[:4]}")

def cmd_kset(h, p, q0, q1, B=3000):
    tot = 0.0
    for q in primerange(q0, q1):
        if q == p or q < 11: continue
        K = [s for s in range(1, q) if qr(s, q) and
             hits(Point({2: h, 3: h, 5: h, 7: h, p: h, q: s}, T=None,
                        prec={2: 3, 3: 1, 5: 1, 7: 1, p: 1, q: 1}), B, need=q, first=True)]
        tot += len(K) / ((q - 1) / 2)
        print(f"q={q}: |K|={len(K)} of {(q - 1) // 2}, K={K}; running sum of |K|/((q-1)/2): {tot:.2f}", flush=True)

def cmd_parity(trials=120):
    random.seed(1)
    def v(x, p):
        k = 0
        while x % p == 0: x //= p; k += 1
        return k
    obs = defaultdict(set)
    for _ in range(trials):
        p = random.choice([11, 13, 17, 19, 23]); R = {}
        for l in PR:
            if l == 2: R[l] = random.choice([1, 9, 17, 25]) + 32 * random.randrange(100)
            elif l == p: R[l] = random.choice([u for u in range(1, p) if not qr(u, p)]) + p * random.randrange(p * p)
            else: R[l] = pow(random.randrange(1, l), 2, l) + l * random.randrange(l * l)
        for fam, (x, y, big), m, r in hits(Point(R, T=1, prec={l: 3 for l in PR}), 150, need=p, ppow=(p, 2)):
            obs[fam].add((v(x, p), v(y, p), v(big, p)))
    for f in sorted(obs):
        print(f, "(v_p of the three parameters, in the order of the family's definition):", sorted(obs[f]))

def cmd_t1(p0, p1, B=3000):
    for p in primerange(max(p0, 11), p1):
        unc = [u for u in range(1, p) if not qr(u, p) and
               not hits(Point({p: u}, T=1, prec={p: 1}), B, need=p, first=True)]
        print(f"p={p}: nonresidues u mod p whose point (u at p, 1 elsewhere) lies in no family class "
              f"with p || modulus found (pairs <= {B}): {unc}")

if __name__ == "__main__":
    c, a = sys.argv[1], [int(x) for x in sys.argv[2:]]
    {"points": cmd_points, "kset": cmd_kset, "parity": cmd_parity, "t1": cmd_t1}[c](*a)
