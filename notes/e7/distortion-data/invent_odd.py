"""Plain BBMST (Invent. 2022) sieve, Theorems 3.1-3.2 + Corollary 6.3, for ODD coverings with exponent caps
on the first primes.  Head primes 3,5,...,p_k: exponent cap g_p (0 = prime absent, None = unbounded).
At a head prime p with cap g: s1 = sum_{t<=g} p^-t, s3 = sum_{t<=g} (2t+1) p^-t;
  stage cost <= min(s1*C1, s1^2*C3/(4d(1-d)))   (Lemma 3.6 with exponents capped, Lemma 3.7)
  C1 *= 1 + s1/(1-d),  C3 *= 1 + s3/(1-d).
After the cut prime p_k: f_k = C3/mu and success iff f_k <= g_k (Table 1, tail has every exponent).
Output: min over delta-grid and cut of f_k/g_k  (> 1 means the plain sieve cannot certify).  Float; guide only."""
import json, itertools, sys
from fractions import Fraction as Fr
G = {int(k): v for k, v in json.load(open('gk.json')).items()}
PR = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
def s1(p,g): return 1/(p-1) if g is None else sum(p**-t for t in range(1,g+1))
def s3(p,g): return (3*p-1)/(p-1)**2 if g is None else sum((2*t+1)*p**-t for t in range(1,g+1))
DEL = [i/100 for i in range(0,51)]
def best(caps, kcut):
    # Pareto front of (mu, C1, C3) after primes 3..p_kcut (index 2..kcut)
    front = [(1.0, 1.0, 1.0)]
    for k in range(2, kcut+1):
        p = PR[k-1]; g = caps.get(p, None)
        if g == 0: continue
        a1, a3 = s1(p,g), s3(p,g); new = []
        for (mu,C1,C3) in front:
            for d in DEL:
                cost = a1*C1
                if d > 0: cost = min(cost, a1*a1*C3/(4*d*(1-d)))
                m2 = mu - cost
                if m2 <= 0: continue
                new.append((m2, C1*(1+a1/(1-d)), C3*(1+a3/(1-d))))
        new.sort(key=lambda t: (-t[0], t[2]))
        front = []; bestC3 = float('inf')
        for t in new:                       # keep points not dominated in (mu up, C3 down); C1 only via cost
            if t[2] < bestC3 - 1e-12: front.append(t); bestC3 = t[2]
        if not front: return float('inf')
    return min(C3/mu for (mu,C1,C3) in front) / G[kcut]
def run(caps, kmax=6):
    return min((best(caps,k), PR[k-1]) for k in range(2, kmax+1))
if __name__ == "__main__":
    cases = {
      "Thm 1.4 case (3 squarefree, 5 absent)": {3:1, 5:0},
      "HN case (3 absent, 5 any)": {3:0},
      "3 squarefree, rest unbounded": {3:1},
      "3^2 cap, rest unbounded": {3:2},
      "3 unbounded, 5 absent": {3:None, 5:0},
      "all squarefree up to 13 (then unbounded)": {3:1,5:1,7:1,11:1,13:1},
      "3^inf, 5..13 squarefree": {3:None,5:1,7:1,11:1,13:1},
      "everything unbounded": {},
    }
    for name, caps in cases.items():
        r, p = run(caps); print(f"{name:45s} min f_k/g_k = {r:.4f} (cut at p = {p})")
