from fractions import Fraction as F
from math import comb
primerange=lambda a,b:[p for p in range(a,b) if p>1 and all(p%q for q in range(2,int(p**.5)+1))]
X=[F(1)]
for i in range(1,200): X.append(-sum(comb(i-1,j)*X[j] for j in range(i)))
def rho(ws):
    e=[F(1)]+[F(0)]*len(ws)
    for w in ws:
        for k in range(len(e)-1,0,-1): e[k]+=e[k-1]*w
    return sum(X[i]*e[i] for i in range(len(e)))
for start in (3,5):
    ps=list(primerange(start,1000)); prev=F(1); ok=[]
    for k in range(1,len(ps)+1):
        r=rho([F(1,p-1) for p in ps[:k]])
        if not (r>0 and r<=prev): print(start,'chain fails at',ps[k-1],float(r)); break
        prev=r; ok=ps[:k]
    print(start,'passes through',ok[-1], 'rho=',prev, float(prev))
