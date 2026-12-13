"""Brief 124 §1 check: the linear charts against the Lean definitions CondII / CondI (CondFamilies.lean), n < 2000.
 II(c,a): c n + a = d (4 a k c - 1)  <=>  CondII(e,a,n) with divisor d, e = (a+d)/c, k = N/(a d)
 I(a,c) : a n + c = d (4 a k c - n)  <=>  CondI(e,a,n)  with divisor d, e = (a+d)/c, k = N/(a d)
 Chart m (X = m n + 1) readings; each firing must give a Lean-valid (e,a,d)."""
from math import isqrt
def divs(N):
    out=[]
    for d in range(1,isqrt(N)+1):
        if N%d==0: out += [d] if d*d==N else [d,N//d]
    return sorted(out)
def condII(e,a,d,n):
    return (n+e)%4==0 and ((n+e)//4)%a==0 and ((n+e)//4//a)%d==0 and (a+d)%e==0
def condI(e,a,d,n):
    return (e*n+1)%4==0 and ((e*n+1)//4)%a==0 and ((e*n+1)//4//a)%d==0 and (a+d)%e==0
bad=0; nII=nI=0; chartfires=0
for n in range(5,2000,4):
    # all CondII solutions (e <= (n+4)/3 forced)
    S2=set()
    for e in range(1,(n+4)//3+1):
        if (n+e)%4: continue
        N=(n+e)//4
        for a in divs(N):
            for d in divs(N//a):
                if (a+d)%e==0: S2.add((e,a,d))
    # same set from the II(c,a) reading
    T2=set()
    for (e,a,d) in S2:
        c=(a+d)//e; k=(n+e)//4//(a*d)
        if c*n+a != d*(4*a*k*c-1): bad+=1
    cmax=max([(a+d)//e for e,a,d in S2],default=1); amax=max([a for e,a,d in S2],default=1)
    for c in range(1,cmax+1):
        for a in range(1,amax+1):
            for f in divs(c*n+a):
                if f%(4*a*c)==4*a*c-1:
                    D=(c*n+a)//f
                    if (D+a)%c==0:
                        e=(D+a)//c
                        if condII(e,a,D,n): T2.add((e,a,D))
                        else: bad+=1
    if S2!=T2: bad+=1; print("II mismatch",n)
    nII+=len(S2)
    # CondI solutions with e < 4n (finite window), against the I(a,c) reading
    S1=set()
    for e in range(3,min(4*n,400),4):
        N=(e*n+1)//4
        for a in divs(N):
            for d in divs(N//a):
                if (a+d)%e==0: S1.add((e,a,d))
    T1=set()
    for (e,a,d) in S1:
        c=(a+d)//e; k=(e*n+1)//4//(a*d)
        if a*n+c != d*(4*a*k*c-n): bad+=1
        T1.add((a,c))
    # reverse: every reading instance with (a,c) seen gives a Lean-valid triple
    for (a,c) in T1:
        for g in divs(a*n+c):
            if (g+n)%(4*a*c)==0:
                D=(a*n+c)//g; 
                if (D+a)%c==0 and not condI((D+a)//c,a,D,n): bad+=1
    nI+=len(S1)
    # chart readings of X = m n + 1
    for m in range(1,13):
        X=m*n+1; M=4*m
        for f in divs(X):
            if f%M==M-1:   # IIlin: c=m, a=1
                D=X//f; e=(D+1)//m; chartfires+=1
                if (D+1)%m or not condII(e,1,D,n): bad+=1
            if (f+n)%M==0: # Ilin: a=m, c=1
                D=X//f; e=m+D; chartfires+=1
                if not condI(e,m,D,n): bad+=1
        if m%4==0:
            q=m//4
            for c in range(1,isqrt(q)+1):
                if q%(c*c): continue
                K=q//(c*c); Mo=4*K*c
                for f in divs(X):
                    if f%Mo==Mo-1:
                        g=X//f; a=(f+1)//Mo; d=(g+1)//Mo; chartfires+=1
                        if (a+d)%c or not condII((a+d)//c,a,d,n): bad+=1
print("n = 1 mod 4 in [5,2000): CondII triples",nII,"CondI triples (e<min(4n,400))",nI,"chart firings checked",chartfires,"failures",bad)
