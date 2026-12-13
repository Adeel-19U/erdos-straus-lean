# Brief 120 analysis. Input: output files of pell.c. Prints tables used in notes/es-pell.md.
import sys, random, math
from collections import defaultdict
FE=[11,19,23,31,43,47,59,67,71,79,83]
EV=[3+4*i for i in range(50)]
rows=[]
for fn in sys.argv[1:]:
    for L in open(fn):
        if L[0]=='#': continue
        a=L.split('|'); h=a[0].split(); p=int(h[0]); per=int(h[1]); bc=int(h[2])
        d={}
        for tok in h[3:]:
            e,s=tok.split(':'); d[int(e)]=tuple(int(c) for c in s)
        pell=list(map(int,a[1].split())); fer=list(map(int,a[2].split()))
        rows.append((p,per,bc,d,pell,fer))
rows.sort()
n=len(rows); print("hard primes:",n, "range", rows[0][0], rows[-1][0])
random.seed(120)
# --- A. theorem check: witnesses using only CF-primes; control with another prime's CF-primes
cf=[0,0]; ct=[0,0]; W=[0,0]; tot=0
for p,per,bc,d,_,_ in rows:
    for e in EV:
        t=d[e]; tot+=1
        for T in (0,1):
            W[T]+=t[T]; cf[T]+=t[5+T]; ct[T]+=t[7+T]
print("\nA. (p,e) cases:",tot)
for T,nm in ((0,'II'),(1,'I')):
    print(f"  kind {nm}: witness {W[T]}  | from CF-of-sqrt(p) primes only {cf[T]}  | control (other prime's CF primes) {ct[T]}")
# --- B. e selected by CF, matched baseline by (kind, e, p mod e)
base=defaultdict(lambda:[0,0])
for p,per,bc,d,_,_ in rows:
    for e in EV:
        for T in (0,1):
            b=base[(T,e,p%e)]; b[0]+=d[e][T]; b[1]+=1
bE=defaultdict(lambda:[0,0])
for (T,e,r),v in base.items(): bE[(T,e)][0]+=v[0]; bE[(T,e)][1]+=v[1]
print("\nB. e chosen by the continued fraction: observed vs matched baseline (same e, same p mod e)")
for sel,nm in ((2,'e | some Q_k of sqrt p'),(3,'e = some Q_k of sqrt p'),(4,'e | some Q_k of sqrt(p)/2')):
    for T,kn in ((0,'II'),(1,'I')):
        obs=0; exp=0; var=0; expraw=0; cnt=0
        for p,per,bc,d,_,_ in rows:
            for e in EV:
                if d[e][sel]:
                    cnt+=1; obs+=d[e][T]; b=base[(T,e,p%e)]; q=b[0]/b[1]; exp+=q; var+=q*(1-q)
                    be=bE[(T,e)]; expraw+=be[0]/be[1]
        z=(obs-exp)/math.sqrt(var) if var>0 else float('nan')
        print(f"  {nm:28s} kind {kn}: n={cnt:8d} obs={obs:8d} matched exp={exp:10.1f} z={z:+.2f} | unmatched exp (e only)={expraw:10.1f}")
# --- C. features vs witness at e, G-test within strata (kind, e, p mod e), permutation null
def gstat(groups):
    # groups: dict stratum -> list of (feature, W)
    G=0.0
    for s,lst in groups.items():
        nn=len(lst); k=sum(w for _,w in lst)
        if k==0 or k==nn: continue
        cnt=defaultdict(lambda:[0,0])
        for f,w in lst: cnt[f][w]+=1
        for f,(c0,c1) in cnt.items():
            m=c0+c1
            for c,pw in ((c0,(nn-k)/nn),(c1,k/nn)):
                if c>0: G+=2*c*math.log(c/(m*pw))
    return G
def test(name, featfun, es, T, nperm=20):
    groups=defaultdict(list)
    for r in rows:
        for e in es:
            f=featfun(r,e)
            if f is None: continue
            groups[(e,r[0]%e)].append((f,r[3][e][T]))
    Gobs=gstat(groups)
    null=[]
    for _ in range(nperm):
        g2={}
        for s,lst in groups.items():
            fs=[f for f,_ in lst]; random.shuffle(fs); g2[s]=[(f,w) for f,(_,w) in zip(fs,lst)]
        null.append(gstat(g2))
    mu=sum(null)/len(null); sd=math.sqrt(sum((x-mu)**2 for x in null)/(len(null)-1))
    print(f"  {name:38s} kind {'II' if T==0 else 'I'}: G={Gobs:10.1f}  null {mu:10.1f} ± {sd:6.1f}  z={(Gobs-mu)/sd:+.2f}")
print("\nC. does the object predict a witness at e? G-test of independence within (e, p mod e), 20 permutations")
fi={e:i for i,e in enumerate(FE)}
for T in (0,1):
    test("Pell point x/y mod e (11 primes e)", lambda r,e:r[4][fi[e]], FE, T)
    test("Fermat ±a/b mod e (11 primes e)", lambda r,e:r[5][fi[e]], FE, T)
    test("8 | h(-4p) (all 50 e)", lambda r,e:r[2], EV, T)
    test("period of sqrt p mod 4 (all 50 e)", lambda r,e:r[1]%4, EV, T)
    test("period/sqrt p tercile (all 50 e)", lambda r,e:None, EV, T, nperm=0) if False else None
# --- D. per-prime: least e with a witness (any kind) vs invariants
def e1(r):
    for e in EV:
        if r[3][e][0] or r[3][e][1]: return e
    return 999
print("\nD. least witness e (any kind, e<=199) by invariant, stratified by p mod 840 (permutation z)")
SMALLQ=[11,13,17,19,23,29,31,37,41,43]
def pat(p): return tuple(pow(p,(q-1)//2,q)==1 for q in SMALLQ)
def ptest(name,f,strat=lambda r:r[0]%840):
    grp=defaultdict(list)
    for r in rows: grp[strat(r)].append((f(r),e1(r)))
    def stat(g):
        s=0.0
        for c,lst in g.items():
            m=sum(v for _,v in lst)/len(lst)
            a=[v for x,v in lst if x]; 
            if a: s+=sum(v-m for v in a)
        return s
    obs=stat(grp); null=[]
    for _ in range(50):
        g2={}
        for c,lst in grp.items():
            xs=[x for x,_ in lst]; random.shuffle(xs); g2[c]=[(x,v) for x,(_,v) in zip(xs,lst)]
        null.append(stat(g2))
    mu=sum(null)/50; sd=math.sqrt(sum((x-mu)**2 for x in null)/49)
    k=sum(1 for r in rows if f(r))
    print(f"  {name:30s} n={k:7d}: excess sum of e1 = {obs:9.1f}  null {mu:7.1f} ± {sd:6.1f}  z={(obs-mu)/sd:+.2f}  (mean e1 {sum(e1(r) for r in rows if f(r))/max(k,1):.2f} vs all {sum(e1(r) for r in rows)/n:.2f})")
ptest("8 | h(-4p)", lambda r:r[2]==1)
ptest("period = 1 mod 4", lambda r:r[1]%4==1)
med=sorted(r[1]/math.sqrt(r[0]) for r in rows)[n//2]
ptest("long period (> median/sqrt p)", lambda r:r[1]/math.sqrt(r[0])>med)

print("  -- same, stratified by p mod 840 AND the residue pattern (q/p), q = 11..43:")
st=lambda r:(r[0]%840,pat(r[0]))
ptest("8 | h(-4p)", lambda r:r[2]==1, st)
ptest("period = 1 mod 4", lambda r:r[1]%4==1, st)
ptest("long period (> median/sqrt p)", lambda r:r[1]/math.sqrt(r[0])>med, st)
# how much of the period is explained by small residues
import statistics
xs=[sum(pat(r[0])) for r in rows]; ys=[math.log(r[1]/math.sqrt(r[0])) for r in rows]
mx=statistics.mean(xs); my=statistics.mean(ys)
c=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/math.sqrt(sum((x-mx)**2 for x in xs)*sum((y-my)**2 for y in ys))
print(f"  corr(#residues among q=11..43, log(period/sqrt p)) = {c:+.3f}")
