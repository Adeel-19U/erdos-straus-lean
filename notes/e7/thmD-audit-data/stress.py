# Erdos's covering with least modulus 3: moduli = the 14 divisors >= 3 of 120 (re-verify), then every multiple
# N <= 1200 of 120, hubs 3 and 5, moduli >= 3: no exclusion claim may be made.
import itertools, sys
sys.setrecursionlimit(10000)
from harness import *
# search a covering of Z/120 by distinct divisors >= 3 of 120 (exact DFS)
divs=[d for d in range(3,121) if 120%d==0]
def find():
    cov=[False]*120
    def rec(i):
        try: x=cov.index(False)
        except ValueError: return []
        # some unused modulus must cover x; moduli tried in order
        for j in range(i,len(divs)):
            pass
        return None
    # simple: DFS over moduli in order, each picks residue or skip
    best=[None]
    def dfs(j,cov,ch):
        if all(cov): best[0]=list(ch); return True
        if j==len(divs): return False
        m=divs[j]
        unc=sum(1 for c in cov if not c)
        if sum(120//d for d in divs[j:])<unc: return False
        for a in range(m):
            nc=[cov[x] or x%m==a for x in range(120)]
            if nc!=cov and dfs(j+1,nc,ch+[(a,m)]): return True
        return dfs(j+1,cov,ch)
    dfs(0,[False]*120,[])
    return best[0]
c=find(); print("covering of Z/120 with distinct moduli >= 3:", c)
assert c and all(any(x%m==a for a,m in c) for x in range(120))
viol=0; pairs=0
for N in range(120,1201,120):
    for p in (3,5):
        pairs+=1
        h=hyp_exhaustive(N,p,minmod=3); t=tree_search(N,p,minmod=3); te=tree_search(N,p,enl=True,minmod=3)
        claim=(h is True) or t=='CERT' or te=='CERT'
        if claim: viol+=1
        print(N,p,h,t,te,flush=True)
print("pairs",pairs,"violations",viol)
