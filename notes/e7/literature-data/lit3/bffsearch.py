import sys
from bff_funcs import f_test,g_test
B=int(float(sys.argv[1])); K=int(sys.argv[2])
P=[3,5,7,11,13,17,19,23,29,31,37,41,43,47][:K]
best=[]
def rec(i,n,fa):
    if i==len(P):
        if len(fa)>=5:
            sig=1
            for p,s in fa: sig*=(p**(s+1)-1)//(p-1)
            if sig>=2*n and f_test(fa)>=2 and g_test(fa)>=2: best.append(n)
        return
    p=P[i]; m=n; s=0
    rec(i+1,n,fa)
    while m*p<=B:
        m*=p; s+=1; rec(i+1,m,fa+[(p,s)])
rec(0,1,[])
best.sort(); print(len(best),'survivors <=',B,'first',best[:5])
for n in best[:3]:
    x=n; fa=[]
    for p in P:
        s=0
        while x%p==0: x//=p; s+=1
        if s: fa.append((p,s))
    print(n,fa,float(f_test(fa)),float(g_test(fa)))
