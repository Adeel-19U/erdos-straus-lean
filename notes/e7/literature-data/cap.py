# Calibration for Brief 96: odd non-deficient N <= X and which survive the CRT capacity test
# (best pairwise-coprime T = one prime power p^a per chosen prime). Heuristic guide only.
import sys, itertools
X=int(sys.argv[1])
spf=list(range(X+1))
for i in range(2,int(X**.5)+1):
    if spf[i]==i:
        for j in range(i*i,X+1,i):
            if spf[j]==j: spf[j]=i
def fac(n):
    f={}
    while n>1:
        p=spf[n]; f[p]=f.get(p,0)+1; n//=p
    return f
def sigma(f):
    s=1
    for p,e in f.items(): s*=(p**(e+1)-1)//(p-1)
    return s
cands=[];surv=[]
for N in range(3,X+1,2):
    f=fac(N)
    if 2*N>sigma(f): continue
    cands.append(N)
    S=sigma(f)-1  # sum of divisors >1 ; sum N/d over d|N,d>1 = sigma(N)-N... careful
    tot=sigma(f)-N  # sum_{d|N,d>1} N/d = sum_{e|N, e<N} e = sigma-N
    ps=list(f.items()); ok=False
    for choice in itertools.product(*[range(e+1) for p,e in ps]):
        T=[p**a for (p,e),a in zip(ps,choice) if a>0]
        if not T: continue
        P=1;Q=1
        for d in T: P*=d;Q*=d-1
        lhs=tot-sum(N//d for d in T)
        if lhs < (N//P)*Q: ok=True;break
    if not ok: surv.append(N)
print("odd non-deficient <=",X,":",len(cands))
print("not excluded by capacity:",len(surv))
print("first survivors:",surv[:30])
print("survivors divisible by 45:",len([n for n in surv if n%45==0]))
