"""Generalised removal-sieve on an explicit finite prime set (all other primes absent, so no tail), every exponent
unbounded, head = the primes of the set in {3,5,7,11} with the optimistic head point c3 = L3, c1 = 1+(L3-1)/3.
Success iff mu stays > 0 through the last prime.  Prints the best final mu found (coordinate search on deltas)."""
from refined import s1, s3, head_L
import sys
def final_mu(S):
    head = {p: None for p in S if p <= 11}
    L1, L3 = head_L({**{3:0,5:0,7:0,11:0}, **head})
    c1, c3 = 1+(L3-1)/3, L3
    rest = sorted(p for p in S if p > 11)
    W = [(s1(p,None), s3(p,None)) for p in rest]
    def ev(D):
        mu, a, b = 1.0, c1, c3
        for (x,y), d in zip(W, D):
            mu -= x*x*(b-2*a+1)/(4*d*(1-d)); a *= 1+x/(1-d); b *= 1+y/(1-d)
        return mu
    D = [0.3]*len(W); grid = [i/1000 for i in range(5,501)]
    for _ in range(8):
        for i in range(len(D)):
            D[i] = max(grid, key=lambda d: ev(D[:i]+[d]+D[i+1:]))
    return L3, ev(D)
for S in [(3,5,7,11,13,17,19), (3,5,7,11,13,17,23), (3,5,7,11,13,17,10007), (3,5,7,11,13,19,23),
          (3,5,7,11,13), (3,5,7,11), (3,5,7,11,13,17)]:
    L3, mu = final_mu(S); print(S, "L3=%.3f best final mu = %.4f %s" % (L3, mu, "PASS" if mu > 0 else "FAIL"))
