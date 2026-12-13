# matched control: for each of the 200 hardest primes p, 10 random hard primes (not in the list) of the same size:
# uniform from the hard primes in [p/(1+w), p(1+w)], w = 2% widened until at least 40 candidates exist. seed 137.
import random
def ip(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
H={1,121,169,289,361,529}
top=[int(l) for l in open('../es-scout-data/top200.txt')]
ts=set(top); random.seed(137); out=[]
for p in top:
    w=0.02
    while True:
        lo,hi=int(p/(1+w)),int(p*(1+w))
        if (hi-lo)*6/840 < 2000:   # small window: enumerate all hard primes
            c=[n for n in range(lo-lo%840,hi+840,840) for r in H for n in [n+r] if lo<=n<=hi and n not in ts and ip(n)]
            if len(c)>=40: got=random.sample(sorted(c),10); break
            w*=1.5; continue
        got=set()
        while len(got)<10:
            n=random.randrange(lo,hi)|1
            if n%840 in H and n not in ts and ip(n): got.add(n)
        got=sorted(got); break
    out+=[(p,n) for n in sorted(got)]
open('matched.tsv','w').write('top_p\tp\n'+''.join(f'{a}\t{b}\n' for a,b in out))
open('matched.txt','w').write(''.join(f'{b}\n' for a,b in out))
print(len(out),len(set(b for a,b in out)))
