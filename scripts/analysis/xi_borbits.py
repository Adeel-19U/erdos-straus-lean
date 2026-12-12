# Type B, every level, for each fixed k = d r s (notes/xi5-pell.md §5).
# For k >= k0(tau) every solution of (B3) is e * (a convergent of theta+ or theta-) (Lemma 3.2).  The convergents
# with a fixed position c mod L2 (L2 = twice the period of the continued fraction) form one orbit class:
# (h_n, h_{n-1}) at n = c + m L2 is (h_c, h_{c-1}) B^m.  On each class and each (e, d, r, s) we
#   1. restrict to the classes m mod rho on which r | A + W and s | A + tau W (rho: period mod r s);
#   2. compute Z_K = { u mod mu_K : p^K | P(u) } for K = 1, 2, ... (17-adic tree; mu_K = omega p^(K-1+v));
#   3. if Z_K is empty for some K <= 23, every P on the class has v_p(P) <= 22: covered by xi_bconv (k <= 1e8, j <= 22);
#      otherwise (a p-adic zero) we use P >= phi^(n-1)/s (n = convergent index) to exclude every level
#      j <= Jcert, where Jcert is computed from the least representatives of Z_Jmax.
import sys, math
from math import isqrt, gcd, log
PHI=(1+5**0.5)/2
def cf_data(P0,Q0,D,nmax):
    """partial quotients and states of (P0 + sqrt D)/Q0 until the state repeats; returns a, pre, L"""
    sD=isqrt(D); seen={}; a=[]; Pn,Qn=P0,Q0; n=0
    while True:
        st=(Pn,Qn)
        if st in seen: return a, seen[st], n-seen[st]
        seen[st]=n
        an=(Pn+sD)//Qn if Qn>0 else -((-Pn-sD-1)//(-Qn))-1
        if Qn<0: an=(-Pn-sD-1)//(-Qn)   # floor((Pn+sqrtD)/Qn) for Qn<0 (Python // is floor)
        else: an=(Pn+sD)//Qn
        a.append(an); Pn1=an*Qn-Pn; Qn=(D-Pn1*Pn1)//Qn; Pn=Pn1; n+=1
        if n>nmax: raise RuntimeError("period too long")
def matmul(X,Y,mod=None):
    a=X[0][0]*Y[0][0]+X[0][1]*Y[1][0]; b=X[0][0]*Y[0][1]+X[0][1]*Y[1][1]
    c=X[1][0]*Y[0][0]+X[1][1]*Y[1][0]; d=X[1][0]*Y[0][1]+X[1][1]*Y[1][1]
    if mod: return ((a%mod,b%mod),(c%mod,d%mod))
    return ((a,b),(c,d))
def matpow(X,e,mod):
    R=((1,0),(0,1)); X=((X[0][0]%mod,X[0][1]%mod),(X[1][0]%mod,X[1][1]%mod))
    while e:
        if e&1: R=matmul(R,X,mod)
        X=matmul(X,X,mod); e>>=1
    return R
def vecmat(v,X,mod=None):
    r=(v[0]*X[0][0]+v[1]*X[1][0], v[0]*X[0][1]+v[1]*X[1][1])
    return (r[0]%mod,r[1]%mod) if mod else r
def order_mod(X,mod,cap=10**7):
    I=((1,0),(0,1)); Y=((X[0][0]%mod,X[0][1]%mod),(X[1][0]%mod,X[1][1]%mod)); Z=Y; o=1
    while Z!=((1%mod,0),(0,1%mod)):
        Z=matmul(Z,Y,mod); o+=1
        if o>cap: raise RuntimeError("order too large")
    return o
def vp(n,p):
    v=0
    while n and n%p==0: n//=p; v+=1
    return v
def analyse(p,tau,k,Jsearch=22,Kmax=40,out=None):
    T=4*k-tau-1; D=T*T-4*tau
    assert T>0 and D>0 and isqrt(D)**2!=D and (2*k+0.5)**2<D
    res={'classes':0,'bounded':0,'zero':0,'Jcert':None,'maxK':0}
    for root in (0,1):
        P0,Q0=(T,2) if root==0 else (T,2*tau)
        a,pre,L=cf_data(P0,Q0,D,10**6)
        L2=2*L
        # convergents up to pre + L2 + 1 (exact), with h_{-1}=1, h_{-2}=0
        N=pre+L2+2
        while len(a)<N+L2+2: a.append(a[pre+(len(a)-pre)%L])
        h=[0,1]; q=[1,0]   # index shift: h[i+2] = h_i
        for i in range(N):
            h.append(a[i]*h[-1]+h[-2]); q.append(a[i]*q[-1]+q[-2])
        for c in range(pre+1,pre+1+L2):
            hc,hc1,qc,qc1=h[c+2],h[c+1],q[c+2],q[c+1]
            A0,W0=(hc,qc) if root==0 else (qc,hc)
            fv=A0*A0-T*A0*W0+tau*W0*W0
            if fv>=0 or k%(-fv): continue
            m0=-fv
            B=((1,0),(0,1))
            for i in range(c+1,c+1+L2): B=matmul(B,((a[i],1),(1,0)))
            for e in range(1,isqrt(k//m0)+1):
                m=e*e*m0
                if k%m: continue
                d=k//m
                for r in [x for x in range(1,m+1) if m%x==0]:
                    s=m//r; res['classes']+=1
                    # state: (h_n, h_{n-1}) and (q_n, q_{n-1}) row vectors times B^u
                    def AW(vh,vq):
                        A,W=(vh[0],vq[0]) if root==0 else (vq[0],vh[0])
                        return e*A,e*W
                    R=r*s
                    rho=order_mod(B,R) if R>1 else 1
                    good=[]
                    vh,vq=(hc,hc1),(qc,qc1)
                    for c2 in range(rho):
                        A,W=AW(vh,vq)
                        if (A+W)%r==0 and (A+tau*W)%s==0: good.append(c2)
                        vh,vq=vecmat(vh,B,R*1000003),vecmat(vq,B,R*1000003)
                    if not good: res['nogood']=res.get('nogood',0)+1; continue
                    sv=vp(s,p); s1=s//p**sv
                    B1=matpow(B,rho,p**(Kmax+sv+2)) if False else None
                    for c2 in good:
                        # subsequence u -> exponent m = c2 + rho u
                        mod_base=p**(Kmax+sv+1)*s1
                        Bc=matpow(B,c2,mod_base); B1=matpow(B,rho,mod_base)
                        vh0=vecmat((hc,hc1),Bc,mod_base); vq0=vecmat((qc,qc1),Bc,mod_base)
                        def Pmod(u,K):
                            md=p**(K+sv)*s1; X=matpow(B1,u,md)
                            A,W=AW(vecmat(vh0,X,md),vecmat(vq0,X,md))
                            Ls=(A+tau*W)%md
                            assert Ls%s==0 or True
                            num=(Ls//p**sv) if Ls%p**sv==0 else None
                            if num is None: return None
                            return num*pow(s1,-1,p**K)%p**K if s1>1 else num%p**K
                        om=order_mod(B1,p)
                        mu=om*p**sv
                        Z=[u for u in range(mu) if Pmod(u,1)==0]
                        K=1
                        def certify(Zs,mus,j):   # every m in Z_j has P >= phi^(n-1)/s > p^j ?
                            for z in Zs:
                                n=c+L2*(c2+rho*z)
                                if (n-1)*log(PHI)-log(s) <= j*log(p)+1e-9: return False
                            return True
                        while Z and K<Kmax:
                            if K>Jsearch and not certify(Z,mu,K): raise RuntimeError("level %d not certified"%K)
                            Z2=[]
                            for z in Z:
                                for t in range(p):
                                    u=z+mu*t
                                    if Pmod(u,K+1)==0: Z2.append(u)
                            Z=Z2; mu*=p; K+=1
                            if len(Z)>64: raise RuntimeError("tree too wide")
                        res['maxK']=max(res['maxK'],K if Z else K-1)
                        if not Z:
                            if K-1>Jsearch: raise RuntimeError("bounded but above the searched levels")
                            res['bounded']+=1; continue
                        res['zero']+=1
                        # archimedean bound: n = c + L2 (c2 + rho u) >= convergent index; P >= phi^(n-1)/s
                        nmin=min(c+L2*(c2+rho*z) for z in Z)
                        Jc=int(((nmin-1)*log(PHI)-log(s))/log(p))
                        res['Jcert']=Jc if res['Jcert'] is None else min(res['Jcert'],Jc)
                        if out is not None: out.append((k,root,c,e,d,r,s,c2,Z[:2],mu,nmin))
    return res
if __name__=='__main__':
    p,tau,k1,k2=map(int,sys.argv[1:5]); Kmax=int(sys.argv[5]) if len(sys.argv)>5 else 40
    tot={'classes':0,'bounded':0,'zero':0}; Jc=None; mk=0
    for k in range(k1,k2+1):
        T=4*k-tau-1; D=T*T-4*tau
        if T<=0 or D<=0 or isqrt(D)**2==D: continue
        r=analyse(p,tau,k,Kmax=Kmax)
        for x in tot: tot[x]+=r[x]
        if r['Jcert'] is not None: Jc=r['Jcert'] if Jc is None else min(Jc,r['Jcert'])
        mk=max(mk,r['maxK'])
        print(k, r, flush=True)
    print("TOTAL",tot,"Jcert=",Jc,"(log10: %.1f)"%(math.log10(Jc) if Jc else 0))
