# Brief 101: exact verification of the counterexample to McNew-Setty Lemma 4.10 for a SET of distinct moduli.
#   W1 = divisors > 1 of 80 = {2,4,5,8,10,16,20,40,80}, classes below: they cover Z (checked on Z_80).
#   W2 = divisors > 1 of n2 = 3^5 7^2 11 13 17 19 23 29 31 37 41 43 (coprime to 10, so W1, W2 disjoint and every
#        element of W1 is coprime to every element of W2).  Any classes for W2.
#   Lemma 4.10 bound for V = W1 u W2:  B(V) = 1 - Z_V,  Z_V = sum_{S subset V pairwise coprime} (-1)^|S| / lcm S.
#   Pairwise-coprime subsets of V are exactly S1 u S2 (S_i pairwise coprime in W_i), so Z_V = Z_W1 * Z_W2.
#   Z_W1 = -11/80 (brute force below), Z_W2 < 0 (exact, two independent methods), so Z_V > 0 and B(V) < 1,
#   while V covers every integer.  Proportion covered 1 > B(V): the lemma fails.
import math, itertools
from fractions import Fraction as F
from neg import zfull, s
def Z_brute(V):
    tot=F(0)
    def rec(i,l,sign):
        nonlocal tot; tot+=F(sign,l)
        for j in range(i,len(V)):
            if math.gcd(V[j],l)==1: rec(j+1,l*V[j],-sign)
    rec(0,1,1); return tot
W1={2:0,4:1,5:3,8:3,10:1,16:7,20:15,40:7,80:79}
assert sorted(W1)==[d for d in range(2,81) if 80%d==0]
assert all(any(x%m==a for m,a in W1.items()) for x in range(80)), "W1 does not cover"
z1=Z_brute(sorted(W1)); assert z1==F(-11,80); print("W1 covers Z_80 (hence Z); Z_W1 =",z1)
fac2={3:5,7:2,11:1,13:1,17:1,19:1,23:1,29:1,31:1,37:1,41:1,43:1}
n2=math.prod(p**a for p,a in fac2.items()); assert math.gcd(n2,10)==1
z2=zfull([s(p,a) for p,a in fac2.items()])
# second method for Z_W2: sum over divisors d>1 grouped by radical; Z = sum over sets of disjoint nonempty radicals
# = DP over primes in a fixed order with explicit block enumeration (independent of the Stirling-number formula)
P=sorted(fac2); sv={p:s(p,fac2[p]) for p in P}
from functools import lru_cache
@lru_cache(None)
def Zm(mask):
    if mask==0: return F(1)
    i=(mask&-mask).bit_length()-1; rest=mask&~(1<<i); tot=Zm(rest); sub=rest
    while True:
        w=sv[P[i]]*math.prod(sv[P[j]] for j in range(len(P)) if sub>>j&1)
        tot-=w*Zm(rest&~sub)
        if sub==0: break
        sub=(sub-1)&rest
    return tot
assert Zm((1<<len(P))-1)==z2
print("n2 =",n2,"(about %.2e)"%n2,"; Z_W2 =",z2,"=",float(z2))
# sanity: the s-formula agrees with brute force on small divisor sets
for n in [945,1575,3*5*7*11,9*25*7,2*3*5*7]:
    from sympy import factorint
    D=[d for d in range(2,n+1) if n%d==0]
    assert Z_brute(D)==zfull([s(p,a) for p,a in factorint(n).items()]), n
zV=z1*z2; print("Z_V =",zV,"=",float(zV),"> 0; Lemma 4.10 bound B(V) = 1 - Z_V =",float(1-zV),"< 1 = proportion covered")
assert zV>0
print("|V| =",len(W1)+math.prod(a+1 for a in fac2.values())-1,"distinct moduli; lcm = 80*n2 =",80*n2)
