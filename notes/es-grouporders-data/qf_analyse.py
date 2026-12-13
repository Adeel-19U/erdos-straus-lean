"""Brief 124 §4: Q(sqrt(-p)) objects as witness sources. CMH tests (stratified by e and decade, and by p mod 840),
binary feature vs witness at admissible e; and prime-level h(-4p) invariants vs hardness e1(p)."""
import numpy as np, math, sys
from collections import defaultdict
rows=[]; prim=[]
for f,dec in (('/tmp/qf67.txt',6),('/tmp/qf78.txt',7)):
    for line in open(f):
        L,R=line.split('|'); p,h,e1=map(int,L.split())
        t=(h&-h).bit_length()-1; ho=h>>t
        n2=next(q for q in range(2,10**4) if all(q%r for r in range(2,int(q**.5)+1)) and pow(q,(p-1)//2,p)==p-1)
        prim.append((p,h,e1,t,ho,dec,n2))
        for i,tok in enumerate(R.split()):
            e,o,w,wII,wI,rel=map(int,tok.split(':'))
            oo=o
            while oo%2==0: oo//=2
            rows.append(dict(p=p,dec=dec,e=e,first=(i==0),t=t,w=w,F1=int(oo==ho),F3=int(o==h),rel=rel,p840=p%840))
print("pairs (hard p, admissible prime e < 200):",len(rows),"; primes:",len(prim))
def cmh(sel,feat,strat):
    T=defaultdict(lambda:[0,0,0,0])  # n, x(feature=1), w, xw
    for r in rows:
        if not sel(r): continue
        k=strat(r); s=T[k]; x=feat(r); s[0]+=1; s[1]+=x; s[2]+=r['w']; s[3]+=x*r['w']
    O=E=V=0; n1=w1=0; n0=w0=0
    for n,x,w,xw in T.values():
        if n<2: continue
        O+=xw; E+=x*w/n; V+=x*(n-x)*w*(n-w)/(n*n*(n-1))
        n1+=x; w1+=xw; n0+=n-x; w0+=w-xw
    z=(O-E)/math.sqrt(V) if V>0 else float('nan')
    return n1,w1/max(n1,1),n0,w0/max(n0,1),O,E,z
tests=[("[e] generates the odd part of Cl(-4p)",lambda r:True,lambda r:r['F1']),
       ("[e] generates Cl(-4p) (ord = h)",lambda r:True,lambda r:r['F3']),
       ("[e]^hodd = [e0]^(+-1 mod 8 times hodd) (t>=3, e != e0)",lambda r:r['t']>=3 and not r['first'] and r['rel']>0,lambda r:int(r['rel']==1)),
       ("v2(h) >= 3 (8 | h(-4p))",lambda r:True,lambda r:int(r['t']>=3)),
       ("v2(h) >= 4",lambda r:True,lambda r:int(r['t']>=4)),
       ("3 | h(-4p)",lambda r:True,lambda r:int(r['p']%3==0)),]  # placeholder replaced below
hmap={p:h for p,h,*_ in prim}
tests[-1]=("3 | h(-4p)",lambda r:True,lambda r:int(hmap[r['p']]%3==0))
tests.append(("placebo: p mod 840 in {1,121,169}",lambda r:True,lambda r:int(r['p840'] in (1,121,169))))
print("%-58s %8s %6s %8s %6s %9s %9s %7s"%("feature (witness at admissible e)","n(F=1)","rate","n(F=0)","rate","obs","exp","z"))
for name,sel,feat in tests:
    n1,r1,n0,r0,O,E,z=cmh(sel,feat,lambda r:(r['e'],r['dec']))
    print("%-58s %8d %6.3f %8d %6.3f %9d %9.1f %7.2f"%(name,n1,r1,n0,r0,O,E,z))
# prime level: e1 vs invariants, stratified by decade, p mod 840 and n2 band
print("\nprime level: mean e1 by invariant (stratified comparison, z from a permutation-free t-like statistic)")
P=np.array([(p,h,e1,t,ho,dec,n2) for p,h,e1,t,ho,dec,n2 in prim],dtype=np.int64)
e1=P[:,2].astype(float); lg=np.log(P[:,0])
key=P[:,5]*100000+(P[:,0]%840)*100+np.minimum(P[:,6],60)
def strat_diff(x,label):
    num=0.0;var=0.0;d1=[];
    for k in np.unique(key):
        s=key==k; xs=x[s]; ys=e1[s]
        if xs.sum()==0 or xs.sum()==len(xs) or len(xs)<3: continue
        m=ys.mean(); v=ys.var(ddof=1); n=len(xs); k1=xs.sum()
        num+=(ys[xs==1]-m).sum(); var+=k1*(n-k1)/n*v
    print("  %-40s n(F=1)=%6d  mean e1 %.2f vs %.2f   stratified z = %.2f"%(label,x.sum(),e1[x==1].mean(),e1[x==0].mean(),num/math.sqrt(var)))
strat_diff((P[:,3]>=3).astype(int),"8 | h(-4p)")
strat_diff((P[:,3]>=4).astype(int),"16 | h(-4p)")
strat_diff((P[:,1]%3==0).astype(int),"3 | h(-4p)")
strat_diff((P[:,1]%5==0).astype(int),"5 | h(-4p)")
strat_diff((P[:,1]%7==0).astype(int),"7 | h(-4p)")
L=P[:,1]/np.sqrt(P[:,0]); 
for d in (6,7):
    s=P[:,5]==d; med=np.median(L[s])
strat_diff((L>np.median(L)).astype(int),"h/sqrt(p) above median (L(1,chi) large)")
