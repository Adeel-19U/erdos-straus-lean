# max c'(n) over odd non-deficient n<X, and the closest ones
import sys
X=int(sys.argv[1])
Bt=[0,1,0,-1,-1,2,9,9,-50,-267,-413,2180]
spf=list(range(X+1))
for i in range(2,int(X**.5)+1):
    if spf[i]==i:
        for j in range(i*i,X+1,i):
            if spf[j]==j: spf[j]=i
best=[]
for n in range(3,X,2):
    f={};m=n
    while m>1:
        p=spf[m]; f[p]=f.get(p,0)+1; m//=p
    s=1
    for p,a in f.items(): s*=(p**(a+1)-1)//(p-1)
    if s<=2*n: continue
    # n*(c'-1) = sum_{d|n,d>1} B(1,w(d)) n/d = prod-like? compute via multiplicative structure: sum over squarefree support
    divs=[(1,0)]
    for p,a in f.items(): divs=[(d*p**e,w+(e>0)) for d,w in divs for e in range(a+1)]
    tot=sum(Bt[w]*(n//d) for d,w in divs if d>1)
    best.append((tot/n,n))
best.sort(reverse=True)
print("count",len(best)," top:",[(round(c+1,5),n) for c,n in best[:8]])
print("survivors (c'>=2):",[n for c,n in best if c>=1][:20], sum(1 for c,n in best if c>=1))
