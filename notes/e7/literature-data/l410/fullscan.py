# Brief 101: full divisor sets D(n), all n <= LIM: which have Z_{D(n)}(1) > 0 but are outside the Shearer region
# (Z(lam) has a root in (0,1))?  Only these can violate the full-divisor-set form of Lemma 4.10.
import sys
from fractions import Fraction as F
from shearer_odd import zpoly, lam
from neg import s
from sympy import factorint
import sympy as sp
LIM=int(sys.argv[1]); out=[]
for n in range(2,LIM+1):
    c=zpoly([s(p,a) for p,a in sorted(factorint(n).items())]); z1=sum(c)
    if z1<=0: continue
    P=sp.Poly(list(reversed([sp.Rational(x.numerator,x.denominator) for x in c])),lam)
    if P.count_roots(0,1)>0: out.append((n,z1))
print("n <=",LIM,": D(n) with Z(1)>0 outside Shearer region:",len(out),[(n,float(z)) for n,z in out[:30]])
