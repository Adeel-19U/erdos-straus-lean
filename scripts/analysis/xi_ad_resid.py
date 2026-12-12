# For each orbit class with 17^K | R, list the residues R mod N' reachable with every side condition.
import sys
from xi_ad_adic import pell4, matpow, apply, order
def classes(tau, fn, K):
    out=[]
    for l in open(fn):
        if l.startswith('#') or not l.strip(): continue
        d1,s,R,x,y,D,a1,c,ct,reg = l.split(); d1,s,R,D,c=map(int,(d1,s,R,D,c))
        k=4*d1*s*s; B=17*k-2*tau; X,Y=pell4(B*B-4*tau*tau)
        M=[[(X+B*Y)//2,-tau*tau*Y],[Y,(X-B*Y)//2]]; Mi=[[M[1][1],-M[0][1]],[-M[1][0],M[0][0]]]
        v1=apply(M,(c,R)); A=M if (v1[0]>0 and v1[1]>R) else Mi
        o=order(A,17); cls=[(n,o) for n in range(o) if apply(matpow(A,n,17),(c,R),17)[1]==0]
        for Kp in range(2,K+1):
            cls=[(n+i*L,L*17) for (n,L) in cls for i in range(17) if apply(matpow(A,n+i*L,17**Kp),(c,R),17**Kp)[1]==0]
        out.append(((d1,s,D),(c,R),A,B,k,cls))
    return out
def reach(tau, cl, K, Np, MLIM=50000):
    (d1,s,D),v0,A,B,k,cls = cl; md=4*d1*s; S=set()
    for (n0,L) in cls:
        big=17**(K+1)*md*tau*17*D*Np; step=matpow(A,L,big); v=apply(matpow(A,n0,big),v0,big); seen=set()
        for m in range(MLIM):
            if v in seen: break
            seen.add(v); c,R=v
            if (B*R-c)%tau==0 and (c+tau*R)%md==0:
                ct=((B*R-c)//tau)%(big//tau)
                if (ct+R)%md==0 and (c+R)%D==0 and (ct+tau*R)%D==0:
                    xr=(c+tau*R)//md; yr=(ct+R)//md
                    if (xr+yr)%D==0 and ((xr+yr)//D)%17: S.add(R%Np)
            v=apply(step,v,big)
    return S
if __name__=='__main__':
    tau=int(sys.argv[1]); fn=sys.argv[2]; K=int(sys.argv[3]); Np=int(sys.argv[4])
    pw=set(); z=1%Np
    for _ in range(Np+1): pw.add(z); z=z*17%Np
    U=set()
    for cl in classes(tau,fn,K):
        S=reach(tau,cl,K,Np); U|=S
        print(cl[0], cl[1][1], sorted(S), 'HIT' if S&pw else '')
    print('union',sorted(U),'target',sorted(pw))
