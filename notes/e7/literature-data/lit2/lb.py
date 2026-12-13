import sys
from fractions import Fraction as F
Bt=[0,1,0,-1,-1,2,9,9,-50]
def fac(n):
    f={};p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
for n in map(int,sys.argv[1:]):
    f=fac(n); divs=[(1,0)]
    for p,a in f.items(): divs=[(d*p**e,w+(e>0)) for d,w in divs for e in range(a+1)]
    cov=sum(Bt[w]*(n//d) for d,w in divs if d>1)
    print(n, "Lemma4.10 max covered", cov, "=> min uncovered", n-cov, " c'=",F(n+cov,n), float(F(n+cov,n)))
