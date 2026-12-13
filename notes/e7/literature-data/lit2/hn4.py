# Hough-Nielsen Thm 4 with |a_n|=1 and N = ALL n>1 with prime factors in P (infinite-exponent limit, an upper bound for any finite subset).
# G_p(x) = (1+x_p) y_p * prod_{q!=p} (1 + (1+x_q) y_q),  y_q = sum_{e>=1} q^-e = 1/(q-1).
from fractions import Fraction as F
import sys
P=[int(a) for a in sys.argv[1:]] or [3,5,7]
y={p:F(1,p-1) for p in P}
x={p:F(0) for p in P}
for it in range(200):
    nx={}
    for p in P:
        g=(1+x[p])*y[p]
        for q in P:
            if q!=p: g*=1+(1+x[q])*y[q]
        nx[p]=g
    if max(abs(float(nx[p]-x[p])) for p in P)<1e-15: break
    x={p:F(nx[p]).limit_denominator(10**12) for p in P}
    if max(x.values())>1e6: print("diverges"); break
print(P,"iters",it, {p:float(v) for p,v in x.items()})
