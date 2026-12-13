# Which prime sets P (containing 3, primes <= 31 plus an open tail) pass the smooth.py test?  Prints maximal passing
# sets with |P| >= 4.  Test is monotone in P (vertices of a subset are vertices of the superset).
import itertools
from smooth import ok
pr=[3,5,7,11,13,17,19,23,29,31]
good=[]
for r in range(4,8):
    found=False
    for P in itertools.combinations(pr,r):
        if 3 not in P: continue
        if r>4 and not all(any(set(Q)<=set(G) for G in good) for Q in itertools.combinations(P,r-1)): continue
        res=ok(P)
        if res[0]: good.append(P); found=True; print(P, res[2], float(res[2]))
    if not found: break
