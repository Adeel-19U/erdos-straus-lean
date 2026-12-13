import sys, itertools
from bff_funcs import f_test, g_test
def fac(n):
    r=[];p=3
    while p*p<=n:
        s=0
        while n%p==0: n//=p; s+=1
        if s: r.append((p,s))
        p+=2
    if n>1: r.append((n,1))
    return r
def gmin(fa):
    best=None
    for perm in itertools.permutations(range(len(fa)),5):
        rest=[fa[i] for i in range(len(fa)) if i not in perm]
        lab=[fa[i] for i in perm]+rest
        v=g_test(lab)
        if best is None or v<best[0]: best=(v,[p for p,_ in lab[:5]])
    return best
for n in map(int,sys.argv[1:]):
    fa=fac(n); b=gmin(fa); print(n,fa,'g(increasing)=',float(g_test(fa)),'min over labelings=',float(b[0]),'labels p1..p5=',b[1])
