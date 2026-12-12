# Two-level covering: U(l,s; l2,s2) = {n : n=1 mod 8, 1 mod 3, QR mod 5,7 and every other prime < l2,
#   n = s mod l, n = s2 mod l2}, both s, s2 non-residues.  Witness classes with 4ab | N.
import sys, math, numpy as np
from hp_cover import divisors, qr, primes_upto
def allowed(q,k,spec):
    m=q**k
    if q==2: return [r for r in range(m) if r%8==1]
    if q==3: return [r for r in range(m) if r%3==1]
    if q in spec: return [r for r in range(m) if r%q==spec[q]]
    return [r for r in range(m) if qr(r,q)]
def classes(pe,spec):
    N=1;res=[0]
    for q,k in pe:
        m=q**k; al=allowed(q,k,spec)
        inv=pow(N,-1,m) if N>1 else 0
        res=[r+N*(((x-r)*inv)%m if N>1 else x) for r in res for x in al]; N*=m
    return N,np.array(res,dtype=np.int64)
def witnesses(N,nonres):
    out=[]
    for D in divisors(N//4):
        par=0
        for q in nonres:
            t=D
            while t%q==0: t//=q; par^=1
        if not par: continue
        for a in divisors(D):
            b=D//a
            if b<a: continue
            for e in divisors(a+b):
                if e%4!=3: continue
                m=4*D
                out.append((D,a,b,e,2,m,(-e)%m))
                if math.gcd(e,m)==1: out.append((D,a,b,e,1,m,(-pow(e,-1,m))%m))
    out.sort(key=lambda w:(w[0],w[3],-w[4]))
    return out
def cover(pe,spec):
    N,R=classes(pe,spec)
    W=witnesses(N,list(spec))
    who=np.full(len(R),-1,dtype=np.int64); cache={}
    for i,w in enumerate(W):
        m,r0=w[5],w[6]
        if m not in cache: cache[m]=R%m
        who[(cache[m]==r0)&(who<0)]=i
        if (who>=0).all(): break
    return N,R,who,W
