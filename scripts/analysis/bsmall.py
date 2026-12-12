# type-B solutions for the small k where the Legendre criterion of xi_bconv does not apply
# (indefinite form, non-square discriminant).  Classical bound (Nagell): every class of solutions of
# X^2 - D y^2 = N (N < 0) has a member with 0 < y <= y1 sqrt(|N|) / sqrt(2 (x1 - 1)), (x1, y1) the least
# solution of x^2 - D y^2 = 1.  X = 2x - T y.
import sys
from math import isqrt
def pell1(D):
    a0=isqrt(D); m,dd,a=0,1,a0; h1,h0,k1,k0=a0,1,1,0
    while h1*h1-D*k1*k1!=1:
        m=dd*a-m; dd=(D-m*m)//dd; a=(a0+m)//dd; h1,h0=a*h1+h0,h1; k1,k0=a*k1+k0,k1
    return h1,k1
def solve(p,tau,k,J):
    T=4*k-tau-1; D=T*T-4*tau; out=[]
    if T<=0 or D<=0 or isqrt(D)**2==D: return None
    x1,y1=pell1(D); bound=k*p**J
    for m in [m for m in range(1,k+1) if k%m==0]:
        N=-4*m; ymax=int(y1*(4*m)**0.5/(2*(x1-1))**0.5)+2
        seeds=set()
        for y in range(1,ymax+1):
            X2=D*y*y+N
            if X2>=0 and isqrt(X2)**2==X2:
                X=isqrt(X2); seeds.add((X,y)); seeds.add((-X,y))
        for (X,y) in seeds:
            for sgn in (1,-1):
                cx,cy=X,y
                for _ in range(400):
                    # x = (X + T y)/2
                    if cy>0 and (cx+T*cy)%2==0:
                        x=(cx+T*cy)//2
                        if x>0 and x+tau*cy<=bound: out.append((m,x,cy))
                    if abs(cx)+abs(cy)>10*bound: break
                    cx,cy=(cx*x1+D*cy*y1*sgn, cx*y1*sgn+cy*x1)
    res=set()
    for (m,A,W) in out:
        d=k//m
        for r in range(1,m+1):
            if m%r: continue
            s=m//r
            if (A+W)%r or (A+tau*W)%s: continue
            P=(A+tau*W)//s; g=(A+W)//r
            assert 4*d*A*W==g*P+1
            v=0; Q=P
            while Q%p==0: Q//=p; v+=1
            if Q==1 and v>=1: res.add((v,k,d,r,s,A,W))
    return res
if __name__=='__main__':
    p,tau,J=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
    for k in range(1,200):
        T=4*k-tau-1; D=T*T-4*tau
        if T>0 and D>0 and isqrt(D)**2!=D and (2*k+0.5)**2>D:
            r=solve(p,tau,k,J)
            for h in sorted(r): print("HIT p=%d tau=%d j=%d k=%d d=%d r=%d s=%d A=%d W=%d"%((p,tau)+h))
