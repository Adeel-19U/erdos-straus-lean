# Brief 64. Usage: python3 scripts/analysis/nonsq_extra.py TAU...
# For a given tau, search coprime pairs (a,c) by increasing 4ac for an odd prime power Z | a+tau*c, Z ≡ -d (4ac), d | a+c.
import sys
from math import gcd
from sympy import factorint, divisors
def first_hit(t, L=4000):
    for q in range(4, L+1, 4):
        m=q//4
        for a in divisors(m):
            c=m//a
            if gcd(a,c)!=1: continue
            N=a+t*c; ok={(-d)%q for d in divisors(a+c)}
            for l,v in factorint(N).items():
                if l==2: continue
                z=1
                for _ in range(v):
                    z*=l
                    if z%q in ok:
                        d=next(d for d in divisors(a+c) if (z+d)%q==0)
                        mu,k,b=N//z,(z+d)//q,(a+c)//d
                        assert 4*mu*k*a*b*c==mu*a+mu*c+a*b+t*b*c
                        return (a,c,z,(mu,k,a,b,c))
    return None
if __name__=="__main__":
    for t in map(int,sys.argv[1:]): print(t, t%16, first_hit(t))
