# Type-ad search by the invariants (d1, s), every a1 at once (notes/xi5-pell.md §4).
# Type-ad data with delta = 1 (enough, by Lemmas 2.2-2.3 of xi5-all-levels): Q = p^(2j-1), P = p^j,
#   4 d1 x y = Q + D,  x + y = a1 D,  p ∤ a1 d1,  centre tau:  X + tau Y = s P,  {X, Y} = {x, y}.
# With G = gcd(X, Y), X = G u, Y = G v:   G a1 M = p s^2 (u + v),   M = 4 kappa u v - (u + tau v)^2 > 0,
# kappa = p d1 s^2, and M divides L = p s^2 (4 kappa + (tau - 1)^2).  u + tau v = s'' p^i with s'' | s, and
# v = (kappa Y0 +- z)/(2 kappa tau), a root of 4 kappa tau v^2 - 4 kappa Y0 v + Y0^2 + M = 0 (Y0 = u + tau v), so
#   kappa ((kappa - tau) Y0^2 - tau M) must be a square.
# Searching i <= I finds every solution with level j <= I - v_p(s).  Every hit is re-checked from the definitions.
import sys, math
from gmpy2 import mpz, is_square, isqrt
from sympy import factorint, divisors
def divs_from(fs):
    ds=[1]
    for q,e in fs.items(): ds=[d*q**k for d in ds for k in range(e+1)]
    return ds
def merge(*fs):
    out={}
    for f in fs:
        for q,e in f.items(): out[q]=out.get(q,0)+e
    return out
def vp(n,p):
    v=0
    while n%p==0: n//=p; v+=1
    return v,n
def search(p,tau,d1,s,I,hits,stats):
    kap=p*d1*s*s
    L_f=merge({p:1},{q:2*e for q,e in factorint(s).items()},factorint(4*kap+(tau-1)**2))
    Ms=divs_from(L_f); sdivs=divisors(s)
    for M in Ms:
        for s2 in sdivs:
            Y0=mpz(s2)
            for i in range(I+1):
                if i: Y0*=p
                Dl=kap*((kap-tau)*Y0*Y0-tau*M)
                if Dl<=0 or not is_square(Dl): continue
                z=isqrt(Dl)
                for num in (kap*Y0+z,kap*Y0-z):
                    if num<=0 or num%(2*kap*tau): continue
                    v=num//(2*kap*tau); u=Y0-tau*v
                    if u<=0 or math.gcd(int(u),int(v))!=1: continue
                    assert 4*kap*u*v-(u+tau*v)**2==M
                    stats['sol']+=1
                    c=p*s*s*(u+v)
                    if c%M: continue
                    c//=M
                    if c%(s//s2): continue
                    c//=(s//s2)
                    e,a1=vp(c,p); j=i+e
                    if j<1: continue
                    G=(s//s2)*p**e
                    X,Y=G*u,G*v; Q=p**(2*j-1)
                    if (X+Y)%a1: continue
                    D=(X+Y)//a1
                    if 4*d1*X*Y!=Q+D or X+tau*Y!=s*p**j or a1%p==0 or d1%p==0: raise SystemExit("check failed")
                    hits.append((j,d1,s,int(a1),int(X),int(Y),int(D)))
if __name__=='__main__':
    p,tau,D1,S,I=map(int,sys.argv[1:6])
    hits=[]; stats={'sol':0}
    for d1 in range(1,D1+1):
        if d1%p==0: continue
        for s in range(1,S+1): search(p,tau,d1,s,I,hits,stats)
    for h in sorted(set(hits)): print("HIT p=%d tau=%d j=%d d1=%d s=%d a1=%d X=%d Y=%d D=%d"%((p,tau)+h))
    print("p=%d tau=%d d1<=%d s<=%d I=%d: conic points %d, hits %d"%(p,tau,D1,S,I,stats['sol'],len(set(hits))))
