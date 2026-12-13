"""Brief 124 §1: can Phi_k(p) (3 <= k <= 12) be the factored integer of any Type I/II solution?
Paper: only the readings with m = (Phi_k(p)-1)/p survive (endpoint argument); IIlin and Ilin are impossible by size,
Idir needs m = 3 mod 4 (never: m = Phi_k(1)-1 mod 4), so only IIquad (4 | m: k = 5,6,10,12) is left.
IIquad at m is exactly a Type II solution (e,a,d), p + e = 4adK, a + d = ce, with 4Kc^2 = m.
Check: enumerate ALL Type II solutions of every prime p = 1 mod 4 below B and collect 4Kc^2."""
from math import isqrt
def divs(N):
    out=[]
    for d in range(1,isqrt(N)+1):
        if N%d==0: out += [d] if d*d==N else [d,N//d]
    return out
def phi_k(k,x):
    import functools
    # integer cyclotomic polynomials via division of x^k-1
    P={1:x-1,2:x+1,3:x*x+x+1,4:x*x+1,5:x**4+x**3+x**2+x+1,6:x*x-x+1,7:sum(x**i for i in range(7)),
       8:x**4+1,9:x**6+x**3+1,10:x**4-x**3+x**2-x+1,11:sum(x**i for i in range(11)),12:x**4-x**2+1}
    return P[k]
B=3000
pr=[p for p in range(5,B) if p%4==1 and all(p%q for q in range(2,isqrt(p)+1))]
hits=0; tot=0; Mlist_max=0
for p in pr:
    Ms=set()
    for e in range(3,(p+4)//3+1,4):
        N=(p+e)//4
        for a in divs(N):
            for d in divs(N//a):
                if (a+d)%e==0:
                    K=N//(a*d); c=(a+d)//e; Ms.add(4*K*c*c); tot+=1
    Mlist_max=max(Mlist_max,max(Ms) if Ms else 0)
    for k in range(3,13):
        m=(phi_k(k,p)-1)//p
        if m in Ms: hits+=1; print("HIT p=%d k=%d"%(p,k))
print(len(pr),"primes p=1 mod 4 <",B,"; Type II solutions",tot,"; hits with m=(Phi_k(p)-1)/p, 3<=k<=12:",hits)
print("largest 4Kc^2/p seen:", max(1,Mlist_max)//1)
