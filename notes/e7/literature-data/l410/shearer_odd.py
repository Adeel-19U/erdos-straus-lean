# Brief 101: Shearer-region check for the divisor set D(n) = {d | n, d > 1}, n odd non-deficient.
# Z_n(lam) = sum over pairwise-coprime S subset D(n) of (-lam)^|S| / prod S
#          = sum over partial set-partitions {B_1..B_k} of the primes of n of prod_j (-lam * prod_{p in B_j} s_p),
# s_p = sum_{e=1}^{a_p} p^-e.  If Z_n(lam) > 0 for all lam in [0,1], Shearer's lemma (notes/e7/l410.md) gives
# uncovered density >= Z_n(1) > 0 for every choice of classes, so n is not a covering number (distinct moduli).
# Exact: Fractions + Sturm sequence (sympy count_roots) on (0,1].
import sys
from fractions import Fraction as F
from functools import lru_cache
import sympy as sp
lam=sp.symbols('lam')
def fac(n):
    f={};p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1 if p==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f
def zpoly(s):            # s: list of Fractions, one per prime; returns coefficient list c[k] of (-lam)^k... as poly in lam
    k=len(s)
    # DP over subsets: P[mask] = sum over partial partitions of primes in 'mask' (each prime used or not) -- do recursion on lowest prime
    @lru_cache(None)
    def Z(mask):         # polynomial (tuple of coeffs in lam) for primes in mask
        if mask==0: return (F(1),)
        i=(mask&-mask).bit_length()-1; rest=mask&~(1<<i)
        res=list(Z(rest))+[F(0)]*k             # prime i unused
        sub=rest
        while True:          # prime i in block {i} U sub
            w=s[i]
            for j in range(k):
                if sub>>j&1: w*=s[j]
            t=Z(rest&~sub)
            for d,c in enumerate(t): res[d+1]-=w*c
            if sub==0: break
            sub=(sub-1)&rest
        while len(res)>1 and res[-1]==0: res.pop()
        return tuple(res)
    return Z((1<<k)-1)
def check(n):
    f=fac(n); s=[sum(F(1,p**e) for e in range(1,a+1)) for p,a in sorted(f.items())]
    c=zpoly(s); P=sp.Poly(list(reversed([sp.Rational(x.numerator,x.denominator) for x in c])),lam)
    z1=sum(c)
    roots=P.count_roots(0,1)   # real roots in [0,1] (closed); Z(0)=1 so a root means failure
    return z1,roots
if __name__=='__main__':
    LIM=int(sys.argv[1]); worst=None; bad=[]; cnt=0
    # sigma sieve for odd n
    import numpy as np
    sig=np.zeros(LIM+1,dtype=np.int64)
    for d in range(1,LIM+1,2): sig[d::2*d]+=d
    for n in range(3,LIM+1,2):
        if sig[n]<2*n: continue
        cnt+=1; z1,r=check(n)
        if r>0 or z1<=0: bad.append((n,z1,r))
        if worst is None or z1<worst[1]: worst=(n,z1)
    print("odd non-deficient n <=",LIM,":",cnt," failures:",bad[:20], len(bad)); print("first failure:", bad[0] if bad else None)
    print("min Z(1) =",float(worst[1]),"at n =",worst[0])
