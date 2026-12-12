# usage: python3 xi_gen_centres.py j seed   (needs sympy)
# Generate level-j centres directly from the family definitions (Elsholtz-Tao Prop. 1.9 forms as tabled in
# notes/frontier-theory.md §1), for points xi(c) = (c at 17, 1 elsewhere).  Independent of xi_levels.c.
import random, sys
from sympy import factorint, divisors
p=17; j=int(sys.argv[1]); P=p**j; random.seed(int(sys.argv[2]))
def v(n):
    k=0
    while n%p==0: n//=p; k+=1
    return k
def unitpart(n): return n//p**v(n)
def nonres(c): return pow(c%p,(p-1)//2,p)==p-1
out=[]
# II1: n = -e mod 4ab, e | a+b, gcd(e,4ab)=1.  Class contains xi(c) iff -e = 1 mod (4ab)' and c = -e mod P.
tries=0
while sum(1 for t in out if t[0]=='ab')<6 and tries<200000:
    tries+=1; al=random.randint(0,j); a=p**al*random.randint(1,60); b=p**(j-al)*random.randint(1,60)
    if v(a)+v(b)!=j: continue
    for e in divisors(a+b):
        from math import gcd
        if gcd(e,4*a*b)!=1: continue
        mp=4*unitpart(a)*unitpart(b)
        if (-e-1)%mp==0:
            c=(-e)%P
            if nonres(c): out.append(('ab',c,f'II1 a={a} b={b} e={e}'))
# II2: n = -4a^2 d mod f, 4ad | f+1, v(f)=j.  Contains xi(c) iff -4a^2 d = 1 mod f' and c = -4a^2 d mod P.
tries=0
while sum(1 for t in out if t[0]=='B')<6 and tries<400000:
    tries+=1; a=random.randint(1,300); d=random.randint(1,300); m=4*a*d
    if a%p==0 or d%p==0: continue
    # f = g P with g P = -1 mod m
    from math import gcd
    if gcd(P,m)!=1: continue
    g0=(-pow(P,-1,m))%m
    for g in range(g0 if g0 else m, 40*m, m):
        if g%p==0: continue
        if (4*a*a*d+1)%g==0:
            c=(-4*a*a*d)%P
            if nonres(c): out.append(('B',c,f'II2 a={a} d={d} f={g*P}'))
# I1: n = -f mod 4ad, f | 4a^2 d + 1, v(4ad)=j.  Contains xi(c) iff -f = 1 mod (4ad)' and c = -f mod P.
tries=0
while sum(1 for t in out if t[0]=='ad')<6 and tries<20000:
    tries+=1; al=random.randint(0,j); a=p**al*random.randint(1,40); d=p**(j-al)*random.randint(1,40)
    if v(a)+v(d)!=j: continue
    N=4*a*a*d+1; mp=4*unitpart(a)*unitpart(d)
    for f in divisors(N):
        if (-f-1)%mp==0:
            c=(-f)%P
            if nonres(c): out.append(('ad',c,f'I1 a={a} d={d} f={f}'))
seen=set()
for t in out:
    if t[1] in seen: continue
    seen.add(t[1]); print(t[0],t[1],t[2])
