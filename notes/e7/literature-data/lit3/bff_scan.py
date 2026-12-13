# Per-lcm necessary conditions of Berger-Felzenbaum-Fraenkel (Acta Arith 45 (1986) Thm + Remark; 48 (1987) Thm (8)).
# For each odd n <= LIM with sigma(n) >= 2n, test f(x)>=2 (BFF I) and, if omega>=5, g(w,z)>=2 (BFF II).
# Exact rational arithmetic (Fractions). Primes ordered increasingly (p1 = smallest).
import sys
from fractions import Fraction as F
LIM=int(sys.argv[1])
import numpy as np
spf=np.arange(LIM+1,dtype=np.int32)
for i in range(int(LIM**.5),1,-1):
    if all(i%q for q in range(2,int(i**.5)+1)): spf[i*i::i]=i
spf=spf.tolist()
def fac(n):
    r=[]
    while n>1:
        p=spf[n]; s=0
        while n%p==0: n//=p; s+=1
        r.append((p,s))
    return r
def f_test(fa):
    x=[F(p**s-1,(p-2)*p**s+1) for p,s in fa]
    pr=F(1)
    for xi in x: pr*=1+xi
    return pr-sum(x)
def g_test(fa):
    (p1,s1)=fa[0]
    w=F(p1**s1-1,(p1-2)*p1**s1+1); z1=F(p1**(s1-1)-1,(p1-2)*p1**s1+1)
    z=[z1]+[F(p**s-1,(p-3)*p**s+2) for p,s in fa[1:]]
    pr=1+w
    for zi in z[1:]: pr*=1+zi
    z2,z3,z4,z5=z[1:5]
    return pr-w-(1+w-z1)*sum(z[1:])-z1*z2*z3*z4*z5*(1/z2+2/z3+3/z4+3/z5)
cand=0; surv=[]
for n in range(3,LIM+1,2):
    fa=fac(n)
    sig=1
    for p,s in fa: sig*=(p**(s+1)-1)//(p-1)
    if sig<2*n: continue
    cand+=1
    if f_test(fa)<2: continue
    if len(fa)<5: surv.append(("w<5!",n)); continue
    if f_test(fa)<2: continue
    if g_test(fa)<2: continue
    surv.append(n)
print('odd non-deficient <=',LIM,':',cand,' BFF survivors:',len(surv),' first:',surv[:10])
for n in (11486475,10395,4729725):
    if n<=LIM:
        fa=fac(n); print(n,fa,'f=',float(f_test(fa)),'g=',float(g_test(fa)) if len(fa)>=5 else None)
