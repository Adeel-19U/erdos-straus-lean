# Brief 64: which coprime pairs (a,c), a,c < 40, have S(a,c) = all classes x mod 4ac with (-ac|x) = -1. Usage: python3 scripts/analysis/nonsq_full_pairs.py
from math import gcd
from sympy import jacobi_symbol, divisors
def kron(D,n):  # Kronecker (D/n), n odd positive
    return jacobi_symbol(D% n if n>1 else 0, n) if n>1 else 1
def S(a,c):
    q=4*a*c
    return {(-d)%q for d in divisors(a+c) if gcd(d,q)==1}
def NR(a,c):
    q=4*a*c
    return {x for x in range(1,q) if gcd(x,q)==1 and jacobi_symbol((-a*c)%x,x)==-1}
full=[]
for a in range(1,40):
    for c in range(1,40):
        if gcd(a,c)!=1: continue
        s,n=S(a,c),NR(a,c)
        assert s<=n,(a,c)
        if s==n: full.append((a,c))
print(full)
