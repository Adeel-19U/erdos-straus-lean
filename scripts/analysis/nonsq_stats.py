# Brief 64. Usage: python3 scripts/analysis/nonsq_stats.py HITS  (HITS from nonsq_sieve T 60 HITS plus nonsq_extra hits)
import sys, math
from collections import Counter, defaultdict
pairs=[]
from math import gcd
q=4
while len(pairs)<60:
    m=q//4
    for a in range(1,m+1):
        if m%a==0 and gcd(a,m//a)==1: pairs.append((a,m//a))
    q+=4
idx={p:i for i,p in enumerate(pairs)}
def cls(t):
    if t%4 in (2,3): return 'A:2,3 mod 4'
    if t%8==5: return 'A:5 mod 8'
    if t%16 in (8,12): return 'A:8,12 mod 16'
    if t%8==1: return 'B:1 mod 8'
    if t%32==4: return 'B:4 mod 32'
    if t%32==20: return 'B:20 mod 32'
    return 'B:0 mod 16'
first={}
for line in open(sys.argv[1]):
    t,a,c,Z=map(int,line.split()); first[t]=idx.get((a,c),99)
# class A: always resolved by pair idx 0..2 ?
worstA=max(v for t,v in first.items() if cls(t).startswith('A'))
print("class A worst pair index:",worstA)
for X in (10**4,10**5,10**6,10**7):
    print("X=",X)
    byc=defaultdict(list)
    for t,v in first.items():
        if t<=X: byc[cls(t)].append(v)
    for c in sorted(byc):
        L=byc[c]; n=len(L)
        surv=[sum(1 for v in L if v>=K)/n for K in (1,3,6,10,20,40)]
        print(f"  {c:14s} n={n:8d} surv after K=1,3,6,10,20,40 pairs:", ' '.join(f"{s:.4f}" for s in surv), " max idx",max(L))
