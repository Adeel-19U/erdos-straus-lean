"""Brief 124 §2d: same union-vs-independence test for the ordinary witness charts (witness at e) on the same primes."""
import numpy as np
E=np.loadtxt('/tmp/ech.txt',dtype=np.int64); A=np.loadtxt('/tmp/ch1e9.txt',dtype=np.int64,usecols=(0,1,2))
d=dict(zip(A[:,0],A[:,2])); p=E[:,0]; gm=np.array([d[x] for x in p])
def test(F,label):
    for qs in ([], [11,13], [11,13,17]):
        k=p%840
        for q in qs: k=k*q+p%q
        o=np.argsort(k,kind='stable'); ks=k[o]; Fo=F[o]
        b=np.flatnonzero(np.diff(ks))+1; st=np.r_[0,b]; en=np.r_[b,len(ks)]
        exp=sum((e-s)*np.prod(Fo[s:e].mean(axis=0)) for s,e in zip(st,en)); obs=F.all(axis=1).sum()
        print("%-40s strata 840%-10s single-fail %.3f union obs %4d exp %7.1f obs/exp %.3f"%(label,("+"+",".join(map(str,qs))) if qs else "",F.mean(),obs,exp,obs/exp if exp else float('nan')))
G=np.stack([((gm>>i)&1)==0 for i in range(12)],axis=1)
W=np.stack([((E[:,1]>>i)&1)==0 for i in range(12)],axis=1)
print("hard p in [1e8,1e9), every 4th:",len(p))
test(G,"group-order charts m p + 1, m=1..12")
test(W[:,2:],"witness at e, e = 11,15,...,47 (10)")
test(W,"witness at e, e = 3,7,...,47 (12)")
test(G[:,:10],"group-order charts m=1..10 (10)")
