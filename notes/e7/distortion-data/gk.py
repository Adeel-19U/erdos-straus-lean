"""Reproduce BBMST Invent. 2022, Section 6, Table 1: thresholds g_k (float; guide only).
Recursion (23) with optimal delta (25); termination Theorem 6.1 (k>=10, f_k <= (log k+loglog k-3)^2 k)."""
import math, sys
def primes(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
P = [None]+primes(2_000_000)          # P[k] = k-th prime
def ok(f, k, kmax=len(P)-1):
    """True if starting from f_k = f the recursion reaches Theorem 6.1."""
    for i in range(k+1, kmax+1):
        p = P[i]; a = (3*p-1)/(p-1)**2; b = 1/(4*(p-1)**2)
        if i-1 >= 10:
            lam = math.log(i-1)+math.log(math.log(i-1))-3
            if lam > 0 and f <= lam*lam*(i-1): return True
        d = (1+a)/(1+math.sqrt(1+a*(1+a)/(b*f)))
        if b*f >= d*(1-d): return False
        f = (1+a/(1-d))/(1-b*f/(d*(1-d)))*f
    return None
def g(k):
    lo, hi = 0.0, 1e4*max(1,k)**2
    for _ in range(60):
        mid = (lo+hi)/2
        r = ok(mid, k)
        if r is None: r = False
        lo, hi = (mid, hi) if r else (lo, mid)
    return lo
if __name__ == "__main__":
    for k in [1,2,3,4,5,6,7,8,9,10,21]:
        print(k, P[k], "%.6f" % g(k), flush=True)
