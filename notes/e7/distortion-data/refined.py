"""The BBMST square-free proof (ANT 2021, Sec. 5) with exponents allowed: 'remove all classes whose modulus is a
prime power, then sieve' (see notes/e7/distortion.md Sec. 2).  Per-prime weights after the removal, worst case over
the removed classes, cap g (None = unbounded):
   w(t)  = p^(g-t) (p-1) / ((p-2) p^g + 1)        (largest share of Y_p in one ball of level t)
   s1    = sum_t w(t)      = (p^g-1)/((p-2)p^g+1)  (= BFF's x_p)        g=1: 1/(p-1)
   s3    = sum_t (2t+1)w(t)                                              g=1: 3/(p-1)
Generalised Lemma 5.3 recursion (primes 13..73), bound (13):
   mu_k = mu_{k-1} - s1_k^2 (c3 - 2 c1 + 1)/(4 d(1-d)),  c_x *= 1 + s_x/(1-d)  (x = 1, 3),  f21 = c3/mu_21.
Success iff f21 <= 138.877 (ANT Cor. 5.2; tail p > 73 handled for all exponents by Invent Sec. 6).
Head {3,5,7,11}: for ANY measure P5 on the uncovered set, c(I,levels) >= prod 1/N(p,t), N(p,t) = p^t-(p^t-1)/(p-1),
so c5(3) >= L3 := prod_p (1 + sum_t (2t+1)/N(p,t)) and c5(1) <= 1 + (c5(3)-1)/3.  Float; guide only."""
import sys, json
PR = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]
GMAX = 60
def w(p, g, t):
    if g is None: return p**-t * (p-1)/(p-2)
    return p**(g-t)*(p-1)/((p-2)*p**g+1)
def s1(p,g): return sum(w(p,g,t) for t in range(1, (g or GMAX)+1))
def s3(p,g): return sum((2*t+1)*w(p,g,t) for t in range(1, (g or GMAX)+1))
def N(p,t): return p**t - (p**t-1)//(p-1)
def head_L(caps):
    L1 = L3 = 1.0
    for p in (3,5,7,11):
        g = caps.get(p,1)
        if g == 0: continue
        L1 *= 1 + sum(1/N(p,t) for t in range(1,(g or GMAX)+1))
        L3 *= 1 + sum((2*t+1)/N(p,t) for t in range(1,(g or GMAX)+1))
    return L1, L3
def f21(c1, c3, caps, deltas=None, iters=6):
    ps = PR[5:21]
    S = [(s1(p,caps.get(p,1)), s3(p,caps.get(p,1))) if caps.get(p,1)!=0 else None for p in ps]
    def ev(D):
        mu, a, b = 1.0, c1, c3
        for (s,d) in zip(S,D):
            if s is None: continue
            mu -= s[0]**2*(b-2*a+1)/(4*d*(1-d))
            if mu <= 0: return float('inf')
            a *= 1+s[0]/(1-d); b *= 1+s[1]/(1-d)
        return b/mu
    D = list(deltas) if deltas else [0.3]*len(ps)
    grid = [i/1000 for i in range(5,501)]
    for _ in range(iters):
        for i in range(len(ps)):
            best = min(grid, key=lambda d: ev(D[:i]+[d]+D[i+1:])); D[i] = best
    return ev(D), D
def worst_on_line(phi, caps, step=0.05):
    """max over c1 in [1,5] of f21 at (c1, phi + 3 c1/4) (the dominating points of Lemma 5.3)."""
    worst = (0, None); D = None
    c1 = 1.0
    while c1 <= 5.0 + 1e-9:
        v, D = f21(c1, phi+0.75*c1, caps, D, iters=3)
        if v > worst[0]: worst = (v, c1)
        c1 += step
    return worst
if __name__ == "__main__":
    out = {}
    # 1. validation: square-free everywhere, phi = 9.019 (ANT: max 138.873682)
    v = worst_on_line(9.019, {}); print("squarefree, phi=9.019: worst f21 = %.4f at c1 = %.2f" % v); out['val'] = v
    json.dump(out, open('refined.json','w'))
