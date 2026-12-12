# Route 1 (congruence obstructions), type B: on the orbit classes with a 17-adic zero, the subsequence with
# 17^K | P still meets every residue class mod N' that a congruence obstruction would have to avoid.
# For each such class and K, we sample u = z_K + mu_K t (t < Tmax), compute P mod lcm(1..Nmax), and test,
# for every N' <= Nmax prime to 17, whether some sampled P is = 17^j (mod N') for some j >= K, i.e.
# P mod N' lies in the subgroup <17> mod N'.
import sys, math
import xi_borbits as X
from math import gcd, isqrt
def subgroup17(N):
    S=set(); x=17%N
    for _ in range(N+1):
        S.add(x); x=x*17%N
    return S
def run(p,tau,ks,K,Nmax,Tmax):
    Lc=1
    for n in range(2,Nmax+1): Lc=Lc*n//gcd(Lc,n)
    need={N:subgroup17(N) for N in range(2,Nmax+1) if N%p}
    done=set(); report=[]
    for k in ks:
        out=[]; X.analyse(p,tau,k,Kmax=K,out=out)
        for (k_,root,c,e,d,r,s,c2,Zs,mu,nmin) in out:
            # rebuild the class (same code path as analyse)
            T=4*k-tau-1; D=T*T-4*tau; P0,Q0=(T,2) if root==0 else (T,2*tau)
            a,pre,L=X.cf_data(P0,Q0,D,10**6); L2=2*L
            while len(a)<c+L2+5: a.append(a[pre+(len(a)-pre)%L])
            h=[0,1]; q=[1,0]
            for i in range(c+1): h.append(a[i]*h[-1]+h[-2]); q.append(a[i]*q[-1]+q[-2])
            B=((1,0),(0,1))
            for i in range(c+1,c+1+L2): B=X.matmul(B,((a[i],1),(1,0)))
            rho=X.order_mod(B,r*s) if r*s>1 else 1
            Mb=Lc*s*p**(K+2)
            for z in Zs[:1]:
                m0=c2+rho*z; step=rho*mu
                Bm=X.matpow(B,m0,Mb); Bs=X.matpow(B,step,Mb)
                vh=X.vecmat((h[c+2],h[c+1]),Bm,Mb); vq=X.vecmat((q[c+2],q[c+1]),Bm,Mb)
                for t in range(Tmax):
                    A,W=(vh[0],vq[0]) if root==0 else (vq[0],vh[0])
                    Lv=e*(A+tau*W)%Mb; assert Lv%s==0
                    Pm=Lv//s                          # P mod Lc*p^(K+2)
                    assert Pm%p**K==0
                    for N,S in need.items():
                        if N not in done and Pm%N in S: done.add(N)
                    vh=X.vecmat(vh,Bs,Mb); vq=X.vecmat(vq,Bs,Mb)
        print("k=%d: N' <= %d met so far: %d of %d"%(k,Nmax,len(done),len(need)),flush=True)
    miss=sorted(set(need)-done)
    print("K=%d: moduli N' <= %d (prime to 17) with no sampled P = 17^j mod 17^K N': %s"%(K,Nmax,miss))
if __name__=='__main__':
    p,tau,K,Nmax,Tmax=map(int,sys.argv[1:6]); ks=[int(x) for x in sys.argv[6].split(',')]
    run(p,tau,ks,K,Nmax,Tmax)
