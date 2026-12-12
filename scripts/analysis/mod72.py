# residues of P mod N' on the subsequences with 17^K | P, for every orbit class with a 17-adic zero
import sys, xi_borbits as X
from collections import Counter
p=17; tau=int(sys.argv[1]); k1,k2=int(sys.argv[2]),int(sys.argv[3]); K=int(sys.argv[4]); Np=int(sys.argv[5])
target=set(pow(17,j,Np) for j in range(K,K+400))
tot=Counter(); bad=[]
for k in range(k1,k2+1):
    T=4*k-tau-1; D=T*T-4*tau
    from math import isqrt
    if T<=0 or D<=0 or isqrt(D)**2==D: continue
    out=[]; X.analyse(p,tau,k,Kmax=K,out=out)
    for (k_,root,c,e,d,r,s,c2,Zs,mu,nmin) in out:
        P0,Q0=(T,2) if root==0 else (T,2*tau)
        a,pre,L=X.cf_data(P0,Q0,D,10**6); L2=2*L
        while len(a)<c+L2+5: a.append(a[pre+(len(a)-pre)%L])
        h=[0,1]; q=[1,0]
        for i in range(c+1): h.append(a[i]*h[-1]+h[-2]); q.append(a[i]*q[-1]+q[-2])
        B=((1,0),(0,1))
        for i in range(c+1,c+1+L2): B=X.matmul(B,((a[i],1),(1,0)))
        rho=X.order_mod(B,r*s) if r*s>1 else 1
        Mb=Np*s*p**(K+2); res=set()
        for z in Zs:
            m0=c2+rho*z; Bm=X.matpow(B,m0,Mb); Bs=X.matpow(B,rho*mu,Mb)
            vh=X.vecmat((h[c+2],h[c+1]),Bm,Mb); vq=X.vecmat((q[c+2],q[c+1]),Bm,Mb)
            for t in range(3000):
                A,W=(vh[0],vq[0]) if root==0 else (vq[0],vh[0])
                Pm=(e*(A+tau*W)%Mb)//s; assert Pm%p**K==0
                res.add(Pm%Np); vh=X.vecmat(vh,Bs,Mb); vq=X.vecmat(vq,Bs,Mb)
        hit=res&target
        tot['classes']+=1; tot['meet' if hit else 'avoid']+=1
        if hit: bad.append((k,d,r,s,sorted(hit)))
print(tau,K,Np,dict(tot)); print('classes meeting 17^j mod N:',bad[:10])
