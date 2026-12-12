# One-sided case [paper + computed]: point eta(tau;T) = tau at primes of T, 1 elsewhere.
# After the reduction gcd(a,b)=1, if every T-prime of ab divides the same side (b), then (a1, Z b1, e)
# with Z the T-part satisfies (*) of hard-primes §3 with that Z. So: eta is in a one-sided class iff some
# solution of (*) for tau has Z T-smooth (Z>1 or Z=1) and gcd(a1 b1, T)=1, verified by a direct check.
import sys
from hp_xi_ab import solutions
def tsmooth(Z,T):
    for q in T:
        while Z%q==0: Z//=q
    return Z==1
def direct(form,tau,T,a,b,e):
    if (a+b)%e: return False
    m=4*a*b; tp=1
    for q in T:
        while m%q==0: m//=q; tp*=q
    if (1+e)%m: return False
    return (tau+e)%tp==0 if form=='II' else (tau*e+1)%tp==0
for line in sys.stdin:
    tau,T=line.split(); tau=int(tau); T=[int(x) for x in T.split(',')]
    hits=[]
    for (form,Z,a1,b1,c1,e,mu,k) in solutions(tau):
        if tsmooth(Z,T) and all(a1*b1%q for q in T):
            ok=direct(form,tau,T,a1,Z*b1,e); hits.append((form,a1,Z*b1,e,ok))
    print(tau,','.join(map(str,T)),len(solutions(tau)),'one-sided hits:',hits,flush=True)
