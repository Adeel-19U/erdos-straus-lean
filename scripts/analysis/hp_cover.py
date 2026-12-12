# Covering search: for prime l and non-residue s mod l, can the set
#   U(l,s) = {n : n = 1 mod 8, n = 1 mod 3, n = ±1 mod 5, n in {1,2,4} mod 7,
#             n a QR mod every prime 11 <= q < l, n = s mod l}
# (which contains every prime p with n2(p) = l and p = s mod l, p in Mordell's six classes)
# be covered by finitely many witness classes
#   II: n = -e (mod 4ab), e | a+b        I: n*e = -1 (mod 4ab), e | a+b
# with 4ab | N?  Exhaustive over the classes of U mod N.
import sys, itertools, math
from functools import lru_cache
def primes_upto(n): return [q for q in range(2,n+1) if all(q%d for d in range(2,int(q**.5)+1))]
def qr(x,q): x%=q; return x!=0 and pow(x,(q-1)//2,q)==1
def allowed(q,k,l,s):
    """residues mod q^k allowed for U at prime q"""
    m=q**k
    if q==2: return [r for r in range(m) if r%8==1] if k>=3 else [r for r in range(m) if r%2==1 and (r-1)%min(m,8)==0]
    if q==3: return [r for r in range(m) if r%3==1]
    if q==l: return [r for r in range(m) if r%l==s]
    return [r for r in range(m) if qr(r,q)]
def divisors(n):
    ds=[1]
    for q,k in factor(n).items(): ds=[d*q**i for d in ds for i in range(k+1)]
    return sorted(ds)
def factor(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def witness_classes(N,l):
    """all (ab, a, b, e, kind, modulus 4ab, residue) with 4ab | N, v_l(ab) odd, sorted by ab"""
    out=[]
    for D in divisors(N//4):
        v=0;t=D
        while t%l==0: t//=l; v+=1
        if v%2==0: continue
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
def classes(pe,l,s):
    """all residues mod N=prod q^k of U, via CRT"""
    N=1;res=[0]
    for q,k in pe:
        m=q**k; al=allowed(q,k,l,s)
        # combine res mod N with al mod m
        inv=pow(N,-1,m) if N>1 else 0
        new=[]
        for r in res:
            for x in al:
                t=((x-r)*inv)%m if N>1 else x
                new.append(r+N*t)
        res=new;N*=m
    return N,res
def cover(pe,l,s,W=None):
    N,res=classes(pe,l,s)
    W=W or witness_classes(N,l)
    assign={};left=set(res)
    for w in W:
        m,r0=w[5],w[6]
        hit=[r for r in left if r%m==r0]
        for r in hit: assign[r]=w
        left-=set(hit)
        if not left: break
    return N,res,assign,left
if __name__=="__main__":
    l=int(sys.argv[1]); s=int(sys.argv[2])
    pe=[tuple(map(int,x.split('^'))) for x in sys.argv[3].split(',')]
    N,res,assign,left=cover(pe,l,s)
    used=sorted(set(assign.values()))
    print(f"l={l} s={s} N={N} classes={len(res)} uncovered={len(left)} witnesses used={len(used)} max ab={max((w[0] for w in used),default=0)}")
    for w in used: print("  ab=%d a=%d b=%d e=%d kind=%d mod %d res %d"%w)

import numpy as np
def cover_np(pe,l,s,maxab=None):
    """numpy version: returns N, residues array, index of least-ab witness per class (-1 if none), witness list"""
    N,res=classes(pe,l,s)
    R=np.array(res,dtype=np.int64)
    W=witness_classes(N,l)
    if maxab: W=[w for w in W if w[0]<=maxab]
    who=np.full(len(R),-1,dtype=np.int64)
    cache={}
    for i,w in enumerate(W):
        m,r0=w[5],w[6]
        if m not in cache: cache[m]=R%m
        hit=(cache[m]==r0)&(who<0)
        who[hit]=i
        if (who>=0).all(): break
    return N,R,who,W
