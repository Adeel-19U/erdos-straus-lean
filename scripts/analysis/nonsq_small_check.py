# Brief 64. Usage: gcc -O2 -o za scripts/analysis/zlists_all.c && ./za 200 > /tmp/all.txt
#   python3 scripts/analysis/nonsq_small_check.py /tmp/all.txt notes/zlists-data/zlists.txt
# Check (i) the construction lemma on every solution of (★) for τ ≤ 200 (bijection),
# (ii) Theorem B's explicit primes against notes/zlists-data/zlists.txt.
import math, sys
from sympy import factorint, divisors
from collections import defaultdict
Zl=defaultdict(set); sols=0
for line in open(sys.argv[1]):
    t,mu,k,a,b,c,num,ok=map(int,line.split())
    if not ok: continue
    Z=num//mu; sols+=1
    d=4*k*a*c-Z
    assert d>=1 and (a+c)%d==0 and (a+c)//d==b and (a+t*c)%Z==0, (t,mu,k,a,b,c)
    Zl[t].add(Z)
# compare with Brief 46 file
for line in open(sys.argv[2]):
    p=line.split('|'); t=int(p[0].split()[1]); zs=set(map(int,p[1].split()[1:]))
    assert zs==Zl[t],t
print("bijection checked on",sols,"solutions; Z-lists agree with zlists.txt")
def construct(t,a,c,Z):
    # Z | a+tc, Z ≡ -d mod 4ac, d | a+c  -> (mu,k,a,b,c)
    N=a+t*c; assert N%Z==0
    for d in divisors(a+c):
        if (Z+d)%(4*a*c)==0:
            mu=N//Z;k=(Z+d)//(4*a*c);b=(a+c)//d
            assert 4*mu*k*a*b*c==mu*a+mu*c+a*b+t*b*c
            return (mu,k,a,b,c)
    return None
def thmB(t):
    m16=t%16
    if t%4==2: pair,chi=(1,1),lambda l:l%4==3
    elif t%4==3: pair,chi=(1,2),lambda l:l%8 in(5,7)
    elif t%8==5: pair,chi=(2,1),lambda l:l%8 in(5,7)
    elif m16 in(8,12): pair,chi=(2,1),lambda l:l%8 in(5,7)
    else: return None
    a,c=pair; N=a+t*c
    ls=[l for l in factorint(N) if l>2 and chi(l)]
    assert ls, t
    return pair,ls
cnt=0
for t in range(1,201):
    r=thmB(t)
    if r is None: continue
    pair,ls=r
    for l in ls:
        assert construct(t,*pair,l) is not None
        assert l in Zl[t], (t,l)
    cnt+=1
print("Theorem B classes, tau<=200:",cnt,"tau; every produced prime is in the Brief 46 Z-list")
