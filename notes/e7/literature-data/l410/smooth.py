# Brief 101: no odd covering with all moduli P-smooth, via Shearer.  For fixed lam, Z(lam; s) is multilinear in
# (s_p)_{p in P} (each prime lies in at most one block), so its minimum over the box prod [0, 1/(p-1)] is at a vertex.
# A vertex = a subset Q of P with s_p = 1/(p-1) for p in Q (0 otherwise).  If Z_Q(lam) > 0 on [0,1] for every Q,
# every P-smooth odd n is in the Shearer region with Z_n(1) >= min_Q Z_Q(1) > 0.  Exact (Fractions + Sturm).
import sys, itertools
from fractions import Fraction as F
import sympy as sp
from shearer_odd import zpoly, lam
def ok(P):
    worst=None
    for r in range(1,len(P)+1):
        for Q in itertools.combinations(P,r):
            c=zpoly([F(1,p-1) for p in Q])
            Pl=sp.Poly(list(reversed([sp.Rational(x.numerator,x.denominator) for x in c])),lam)
            if Pl.count_roots(0,1)>0: return False,Q,None
            z1=sum(c)
            if worst is None or z1<worst[1]: worst=(Q,z1)
    return True,worst[0],worst[1]
if __name__=='__main__':
    for P in [(3,5,7),(3,5,11),(3,5,13),(3,7,11),(5,7,11,13),(3,5,7,11),(3,5,7,13),(3,5,11,13)]:
        r=ok(P); print(P, r[0], r[1], r[2], float(r[2]) if r[2] is not None else '')
