# Brief 101: smallest n2 (heuristic search: exponents non-increasing along the primes, excluded primes skipped)
# with Z_{D(n2)}(1) < 0, i.e. c'(n2) > 2, for n2 coprime to a given set of primes. Floats for search, exact check.
import sys, math
from sympy import primerange
from neg import zfull, s
from fractions import Fraction as F
def zf_float(ss):
    e=[1.0]+[0.0]*len(ss)
    for x in ss:
        for k in range(len(e)-1,0,-1): e[k]+=e[k-1]*x
    from neg import u
    uu=u(len(ss)); return sum(uu[k]*e[k] for k in range(len(e)))
excl=set(map(int,sys.argv[1].split(','))); LOGMAX=float(sys.argv[2])
P=[p for p in primerange(3,400) if p not in excl]
best=[None]
def dfs(i,logn,maxe,exps):
    if exps:
        ss=[sum(p**-e for e in range(1,a+1)) for p,a in zip(P,exps)]
        if zf_float(ss)< -1e-9:
            if best[0] is None or logn<best[0][0]:
                best[0]=(logn,list(exps)); print(f"log10 n2={logn/math.log(10):.1f}",dict(zip(P,exps)),flush=True)
            return
    if i>=len(P): return
    for a in range(1,maxe+1):
        l=logn+a*math.log(P[i])
        if l>LOGMAX or (best[0] and l>=best[0][0]): break
        dfs(i+1,l,a,exps+[a])
dfs(0,0.0,12,[])
logn,exps=best[0]; ss=[s(p,a) for p,a in zip(P,exps)]
print("exact Z =",zfull(ss), float(zfull(ss)))
