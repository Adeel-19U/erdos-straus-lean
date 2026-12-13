# Odd n < X: which survive McNew-Setty steps (2) h(n)>2 and (3) c'(n)>=2 (exact rationals).
import sys
from fractions import Fraction as F
from math import comb
X=int(sys.argv[1])
def stirling2(n,k):
    return sum((-1)**(k-j)*comb(k,j)*j**n for j in range(k+1))//__import__('math').factorial(k)
def B(r,n): return -sum((-r)**k*stirling2(n,k) for k in range(1,n+1))
Bt=[B(1,k) for k in range(0,12)]
print("B(1,k) k=1..8:",Bt[1:9])
spf=list(range(X+1))
for i in range(2,int(X**.5)+1):
    if spf[i]==i:
        for j in range(i*i,X+1,i):
            if spf[j]==j: spf[j]=i
def fac(n):
    f={}
    while n>1:
        p=spf[n]; f[p]=f.get(p,0)+1; n//=p
    return f
nd=0; surv=[]
for n in range(3,X,2):
    f=fac(n)
    s=1
    for p,a in f.items(): s*=(p**(a+1)-1)//(p-1)
    if s<=2*n: continue
    nd+=1
    # sum over d|n,d>1 of B(1,omega(d))/d, times n -> integer
    divs=[(1,0)]
    for p,a in f.items():
        divs=[(d*p**e,w+(e>0)) for d,w in divs for e in range(a+1)]
    tot=sum(Bt[w]*(n//d) for d,w in divs if d>1)
    if n+tot>=2*n: surv.append(n)
print("odd non-deficient <",X,":",nd)
print("survive c'(n)>=2:",len(surv))
print("first:",surv[:20])
print("div by 45:",sum(1 for n in surv if n%45==0))
