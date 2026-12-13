# Brief 137 analysis. Usage: python3 analyse.py  (reads full-1e6*.out, big-top200.out, big-matched*.out, sq-mt.out, direct-1e5.txt, full-1e5.out)
import math, glob, statistics as st, collections, sys
def load(files):
    P={}; M=collections.defaultdict(dict); S=collections.defaultdict(list)
    for fn in files:
        for l in open(fn):
            t=l.split()
            if t[0]=='P':
                p=int(t[1]); v=[int(x) for x in t[2:6]]+[int(x) for x in t[7:15]]+[int(x) for x in t[16:20]]
                P[p]=dict(full=v[0],fII=v[1],fI=v[2],fIle=v[3],
                  cI=dict(zip(['a>1,e comp','a>1,e prime','a=1,e comp','a=1,e prime'],v[4:8])),
                  cII=dict(zip(['a>1,e comp','a>1,e prime','a=1,e comp','a=1,e prime'],v[8:12])),
                  eminI=v[12],eminII=v[13],ea1I=v[14],ea1II=v[15])
            elif t[0]=='M': M[int(t[1])][(t[2],int(t[3]))]=(float(t[4]),float(t[5]),float(t[6]))
            elif t[0]=='S': S[int(t[1])].append(tuple(int(x) for x in t[2:8]))
    return P,M,S
def isprime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def auc(scores_pos,scores_neg):  # P(score_pos < score_neg): few-solution primes should have SMALLER main term
    import bisect
    neg=sorted(scores_neg); n=0.0
    for s in scores_pos:
        lo=bisect.bisect_left(neg,s); hi=bisect.bisect_right(neg,s); n+=(len(neg)-hi)+0.5*(hi-lo)
    return n/(len(scores_pos)*len(neg))
def spearman(x,y):
    def rk(v):
        o=sorted(range(len(v)),key=lambda i:v[i]); r=[0]*len(v); i=0
        while i<len(o):
            j=i
            while j+1<len(o) and v[o[j+1]]==v[o[i]]: j+=1
            for k in range(i,j+1): r[o[k]]=(i+j)/2
            i=j+1
        return r
    a,b=rk(x),rk(y); ma,mb=st.mean(a),st.mean(b)
    return sum((u-ma)*(w-mb) for u,w in zip(a,b))/math.sqrt(sum((u-ma)**2 for u in a)*sum((w-mb)**2 for w in b))
out=[]
def pr(*a): out.append(' '.join(str(x) for x in a))
# ---- 0. cross-check
D={int(l.split()[1]):tuple(map(int,l.split()[2:])) for l in open('direct-1e5.txt')}
F,_,_=load(['full-1e5.out'])
bad=sum(1 for p in D if (D[p][1],D[p][2])!=(F[p]['fI'],F[p]['fII']))
pr('## 0. cross-check p < 1e5: primes',len(D),'solutions',sum(v[0] for v in D.values()),'mismatches (fI,fII)',bad)
# ---- 1. full census p < 1e6
P6,M6,S6=load(sorted(glob.glob('full-1e6?.out')))
ps=sorted(P6)
pr('\n## 1. exact census, all hard primes < 1e6:',len(ps),'primes;',sum(P6[p]['fI']+P6[p]['fII'] for p in ps),'solutions')
for lo,hi in [(1e3,1e4),(1e4,1e5),(1e5,3e5),(3e5,6e5),(6e5,1e6)]:
    g=[p for p in ps if lo<=p<hi]
    if not g: continue
    f=[P6[p]['fI']+P6[p]['fII'] for p in g]; fI=[P6[p]['fI'] for p in g]; fII=[P6[p]['fII'] for p in g]
    L3=st.mean(math.log(p)**3 for p in g); m=st.mean(f); v=st.pvariance(f)
    pr(f'[{lo:.0e},{hi:.0e}) n={len(g)} mean f={m:.1f} (fI {st.mean(fI):.1f}, fII {st.mean(fII):.1f}) min f={min(f)} max f={max(f)} f/log^3p={m/L3:.4f} var/mean={v/m:.2f} '
       f'share TypeI={sum(fI)/sum(f):.3f} share a>1={sum(P6[p]["cI"]["a>1,e comp"]+P6[p]["cI"]["a>1,e prime"]+P6[p]["cII"]["a>1,e comp"]+P6[p]["cII"]["a>1,e prime"] for p in g)/sum(f):.3f} '
       f'share e composite={sum(P6[p]["cI"]["a>1,e comp"]+P6[p]["cI"]["a=1,e comp"]+P6[p]["cII"]["a>1,e comp"]+P6[p]["cII"]["a=1,e comp"] for p in g)/sum(f):.3f} '
       f'share TypeI with e>1e4={sum(P6[p]["fI"]-P6[p]["fIle"] for p in g)/sum(f):.3f}')
# dispersion after removing the trend: regress log f on log log p
import itertools
X=[math.log(math.log(p)) for p in ps if p>1e4]; Y=[math.log(P6[p]['fI']+P6[p]['fII']) for p in ps if p>1e4]
mx,my=st.mean(X),st.mean(Y); b=sum((x-mx)*(y-my) for x,y in zip(X,Y))/sum((x-mx)**2 for x in X)
pr(f'fit log f = {my-b*mx:.3f} + {b:.3f} log log p over p in [1e4,1e6) (exponent of log p; Elsholtz-Tao average: 3)')
# least f, top-200 overlap
low=sorted(ps,key=lambda p:P6[p]['fI']+P6[p]['fII'])[:10]
pr('ten smallest f (p, f, fI, fII):',[(p,P6[p]['fI']+P6[p]['fII'],P6[p]['fI'],P6[p]['fII']) for p in low])
# solution parameters: e and a distributions
def solstats(S,P,ps,label,emax=None):
    E=collections.Counter(); A=collections.Counter(); first=collections.Counter(); rk=[]; a1first=0; n=0
    for p in ps:
        sols=[s for s in S[p] if emax is None or s[5]<=emax]
        if not sols: continue
        n+=1; e0=min(s[5] for s in sols); at=[s for s in sols if s[5]==e0]
        kinds=set(); 
        for s in at: kinds.add(('II' if s[0]==2 else 'I')+(' a=1' if s[1]==1 else ' a>1')+(' e prime' if isprime(s[5]) else ' e comp'))
        first[' & '.join(sorted(kinds))]+=1; rk.append((e0+1)//4)
    pr(f'{label}: first solution (least e; all kinds present at that e), n={n}:')
    for k,v in first.most_common(): pr('   ',v,k)
    if rk: pr(f'   rank of least e in the list 3,7,11,...: median {st.median(rk)}, max {max(rk)}; least e max {4*max(rk)-1}')
# e of first solution with prime e and a=1 (the core witness) vs least e
def core_vs_first(P,ps,label):
    gain=[];same=0;tot=0;
    for p in ps:
        d=P[p]; e0=min(x for x in (d['eminI'],d['eminII']) if x>0); 
        a1=[x for x in (d['ea1I'],d['ea1II']) if x>0]; e1=min(a1) if a1 else None
        tot+=1
        if e1==e0: same+=1
        elif e1: gain.append(e1/e0)
    pr(f'{label}: least e overall = least e with a=1 for {same}/{tot}; otherwise a=1 needs e larger by factor median {st.median(gain) if gain else "-"} (max {max(gain) if gain else "-"})')
solstats(S6,P6,ps,'p<1e6')
core_vs_first(P6,ps,'p<1e6')
# ---- 2. top200 vs matched
try:
    PT,MT,ST=load(['big-top200.out']); PC,MC,SC=load(sorted(glob.glob('big-matched*.out')))
except FileNotFoundError: PT={}
if PT:
    import csv
    pr('\n## 2. the 200 hardest primes < 1e10 vs 2,000 matched hard primes (Type II exact; Type I exact for e <= 2e4)')
    for lab,P in [('top200',PT),('matched',PC)]:
        g=sorted(P); fII=[P[p]['fII'] for p in g]; fI=[P[p]['fIle'] for p in g]
        L3=[math.log(p)**3 for p in g]
        a1share=sum(P[p]['cII']['a=1,e prime']+P[p]['cII']['a=1,e comp'] for p in g)/sum(fII)
        cshare=sum(P[p]['cII']['a=1,e comp']+P[p]['cII']['a>1,e comp'] for p in g)/sum(fII)
        pr(f'{lab}: n={len(g)} fII mean {st.mean(fII):.1f} median {st.median(fII)} min {min(fII)} var/mean {st.pvariance(fII)/st.mean(fII):.2f}; fII/log^3p mean {st.mean(a/b for a,b in zip(fII,L3)):.4f}; '
           f'fI(e<=2e4) mean {st.mean(fI):.1f} min {min(fI)}; TypeII a=1 share {a1share:.3f}, e composite share {cshare:.3f}')
    # per-top-prime percentile of fII within its 10 matched
    mt=[l.split() for l in open('matched.tsv')][1:]
    grp=collections.defaultdict(list)
    for a,b in mt: grp[int(a)].append(int(b))
    pct=[sum(PC[q]['fII']<PT[p]['fII'] for q in grp[p])/10 for p in PT if p in grp and all(q in PC for q in grp[p])]
    pr(f'top200 fII percentile within its 10 matched controls: mean {st.mean(pct):.3f} (0.5 = no difference); share below all 10: {sum(1 for x in pct if x==0)/len(pct):.3f}')
    solstats(ST,PT,sorted(PT),'top200 (e<=2e4 both types)',20000)
    solstats(SC,PC,sorted(PC),'matched (e<=2000 both types)',2000)
    core_vs_first(PT,sorted(PT),'top200'); core_vs_first(PC,sorted(PC),'matched')
# ---- 3. main term
def mstar(M,p,E,kinds=('II','I')): return sum(M[p][(k,E)][1] for k in kinds), sum(M[p][(k,E)][2] for k in kinds), sum(M[p][(k,E)][0] for k in kinds)
pr('\n## 3. generalised main term (all real characters: MR; principal + Jacobi: MJ); W = ordered witness pairs (a,b), ab | N, e | a+b')
for lab,P,M in [('p<1e6',P6,M6)]+([('top200',PT,MT),('matched',PC,MC)] if PT else []):
    g=sorted(P)
    for E in (103,499,1999):
        R=[mstar(M,p,E)[0] for p in g]; J=[mstar(M,p,E)[1] for p in g]; W=[mstar(M,p,E)[2] for p in g]
        f=[P[p]['fII']+(P[p]['fI'] if P[p]['full'] else P[p]['fIle']) for p in g]
        few=set(sorted(range(len(g)),key=lambda i:W[i])[:max(1,len(g)//10)])
        pos=[R[i] for i in few]; neg=[R[i] for i in range(len(g)) if i not in few]
        zero=[i for i in range(len(g)) if W[i]==0]
        az=auc([R[i] for i in zero],[R[i] for i in range(len(g)) if W[i]>0]) if zero and len(zero)<len(g) else None
        pr(f'{lab} E={E}: sum W/sum MR={sum(W)/sum(R):.3f} (MJ {sum(W)/sum(J):.3f}); Spearman(MR,W)={spearman(R,W):.3f}, (MR,f)={spearman(R,f):.3f}; '
           f'AUC(bottom-10% W by MR)={auc(pos,neg):.3f}; #W=0: {len(zero)}' + (f', AUC(W=0 by MR)={az:.3f}' if az is not None else '') +
           f'; MR==MJ for {sum(1 for a,b in zip(R,J) if abs(a-b)<1e-6)}/{len(g)}')
try:
    Psq,Msq,_=load(['sq-mt.out'])
    nz=[(n,k) for n in Msq for k,v in Msq[n].items() if v[0]>0 or v[1]>1e-9 or v[2]>1e-9]
    pr(f'squares (Brief 131 list, {len(Psq)} squares in [1e9,2e9), e <= 9999 both kinds, prime and composite e): nonzero W/MR/MJ entries: {len(nz)}; solutions found: {sum(Psq[n]["fII"]+Psq[n]["fIle"] for n in Psq)}')
except FileNotFoundError: pass

pr('\n## 4. main term vs the total count f (normalised by log^3 p; f = fI + fII, fI truncated at e <= 2e4 for the big runs)')
for lab,files in [('p<1e6',sorted(glob.glob('full-1e6?.out'))),('top200',['big-top200.out']),('matched',sorted(glob.glob('big-matched?.out')))]:
    P,M,S=load(files); g=sorted(P)
    for E in (103,1999):
        R=[sum(M[p][(k,E)][1] for k in ('II','I'))/math.log(p)**3 for p in g]
        f=[(P[p]['fII']+(P[p]['fI'] if P[p]['full'] else P[p]['fIle']))/math.log(p)**3 for p in g]
        few=set(sorted(range(len(g)),key=lambda i:f[i])[:len(g)//10])
        pr(lab,'E =',E,': AUC(bottom-10% of f/log^3 p by MR/log^3 p) =',round(auc([R[i] for i in few],[R[i] for i in range(len(g)) if i not in few]),3),'; Spearman =',round(spearman(R,f),3))
open('summary.txt','w').write('\n'.join(out)+'\n'); print('\n'.join(out))

