# Brief 22: the data statements of notes/hard-primes.md, from Brief 15's least-witness data.   [computed]
#   w9.tsv: least_witness.c output for all Mordell-class primes p < 1e9 (regenerated in 20 s, see notes/per-prime.md §6)
#   extremes.tsv: notes/per-prime-data/extremes.tsv (research-notes; primes 1e9..1e11 with least ab >= 1500 etc.)
# usage: python3 hp_data.py w9.tsv extremes.tsv        (~6 min, mostly factoring in Python)
import sys, json, collections
import numpy as np, pandas as pd
from hp_sets import *
from hp_cover import factor
D=os.path.join(HERE,'..','..','notes','hard-primes-data')
C=json.load(open(os.path.join(D,'classes.json')))
L2=json.load(open(os.path.join(D,'level2.json')))
def tag(l,s):
    l=str(l)
    if l not in C: return '>61'
    if str(s) in C[l]['G']: return 'G'
    return 'W' if s in C[l]['W'] else 'P'
df=pd.read_csv(sys.argv[1],sep='\t'); df['P']=np.minimum(df.PII,df.PI)
df['tag']=[tag(l,p%l) for p,l in zip(df.p,df.n2)]
print("== 1. least ab by the class of p mod n2 (p < 1e9) ==")
x=df[df.tag!='>61'].assign(r=lambda t:t.P/t.n2)
print(x.groupby('tag').agg(primes=('p','size'),max_ab=('P','max'),max_ab_over_n2=('r','max'),median_ab_over_n2=('r','median')).to_string())
print("share of primes (n2 <= 61) with p mod n2 in G:", round((x.tag=='G').mean(),4))
print("top 5% by least ab, per n2, share in W+P:")
for l,g in x.groupby('n2'):
    t=g[g.P>=g.P.quantile(0.95)]; print(f"  n2={l}: {len(t)} primes, share in W+P {np.mean(t.tag!='G'):.3f}, share in S {np.mean([p%l in C[str(l)]['S'] for p in t.p]):.3f}")
print("== 2. structure of the least witness (p < 1e9) ==")
def leg(p,q): return pow(p%q,(q-1)//2,q)==q-1
nodd=collections.Counter(); kc=collections.Counter(); smooth=0; usesl=collections.Counter()
for p,P,n2,t in zip(df.p.values,df.P.values,df.n2.values,df.tag.values):
    p=int(p); f=factor(int(P))
    odd=[q for q,e in f.items() if e%2 and q>7 and leg(p,q)]
    nodd[len(odd)]+=1
    k=int(P)
    for q,e in f.items():
        if q>7 and leg(p,q): k//=q**e
    kc[k]+=1; smooth+= max(factor(k).keys(),default=1)<=7
    if t in ('W','P'): usesl['uses n2' if P%n2==0 else 'avoids n2']+=1
print("non-residue primes with odd exponent in ab:",dict(nodd))
print("cofactor k = ab/(non-residue part), most common:",kc.most_common(12),"; 7-smooth share",round(smooth/len(df),5))
print("hard at n2 (p mod n2 in W or P, n2 <= 61): least witness",dict(usesl))
print("== 3. two levels: p hard at l = n2, next non-residue q2 (level2.json) ==")
h=df[df.tag.isin(['W','P'])]
cat=[]; bnd=[]
for p,l,q2 in zip(h.p,h.n2,h.q2):
    v=L2.get(f"{l},{p%l},{q2},{p%q2}"); cat.append(v[0] if v else '?'); bnd.append(v[1] if v and v[0]!='H' else np.nan)
h=h.assign(cat=cat,bound=bnd)
print(h.groupby('cat').P.describe()[['count','mean','50%','max']].to_string())
y=h[h.cat.isin(['G','J'])]; print("least ab <= the level-2 covering bound in every G/J case:",bool((y.P<=y.bound).all()))
print("== 4. extremes 1e9..1e11 (least ab >= 1500) ==")
e=pd.read_csv(sys.argv[2],sep='\t'); e['P']=np.minimum(e.PII,e.PI); e=e[e.P>=1500]
e['tag']=[tag(l,p%l) for p,l in zip(e.p,e.n2)]
print(len(e),"primes; class of p mod n2:",e.tag.value_counts().to_dict())
e['tag2']=[tag(q,p%q) if q<=61 else '>61' for p,q in zip(e.p,e.q2)]
print("class of p mod q2:",e.tag2.value_counts().to_dict())
