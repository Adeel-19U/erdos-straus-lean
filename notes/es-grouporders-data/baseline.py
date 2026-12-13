"""Brief 124 §2c: the same union-vs-independence test on random integers n in Mordell's classes (same size range),
to see whether the deficit is a property of the linear forms m n + 1 or of primes."""
import numpy as np
def load(f): 
    A=np.loadtxt(f,dtype=np.int64,usecols=(0,2)); return A[:,0],A[:,1]
def run(n,mask,label):
    F=np.stack([((mask>>(m-1))&1)==0 for m in range(1,13)],axis=1)
    for qs in ([], [11,13], [11,13,17]):
        k=n%840
        for q in qs: k=k*q+n%q
        o=np.argsort(k,kind='stable'); ks=k[o]; Fo=F[o]
        b=np.flatnonzero(np.diff(ks))+1; st=np.r_[0,b]; en=np.r_[b,len(ks)]
        exp=sum((e-s)*np.prod(Fo[s:e].mean(axis=0)) for s,e in zip(st,en))
        obs=F.all(axis=1).sum()
        print("%-44s n=%7d strata mod 840%-12s single-fail %.3f  union obs %5d exp %7.1f  obs/exp %.3f"%(label,len(n),
              (","+",".join(map(str,qs))) if qs else "",F.mean(),obs,exp,obs/exp))
A=np.loadtxt('/tmp/ch1e9.txt',dtype=np.int64,usecols=(0,1,2)); s=(A[:,1]==1)&(A[:,0]>=10**8)
run(A[s,0],A[s,2],"hard primes in [1e8,1e9)")
n,m=load('/tmp/ch_rand.txt'); run(n,m,"random integers in Mordell classes [1e8,1e9)")
s=(A[:,1]==0)&(A[:,0]>=10**8); run(A[s,0],A[s,2],"control primes (=1 mod 24, not Mordell) [1e8,1e9)")
