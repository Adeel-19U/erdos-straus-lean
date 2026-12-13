"""Brief 138 (guide, float): integer adversary. Pool of minimal integer bad fibres (random sparse directions,
rounded and then made minimal), then a MILP maximising the number of bad fibres within the budgets alpha(K+h).
If the max is >= y_h, the per-fibre Theorem B cannot exclude n with this phi and hub (the adversary wins)."""
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from explore import *
n=int(sys.argv[1]); ch=read_opt(sys.argv[2]); h=int(sys.argv[3]); NP=int(sys.argv[4]) if len(sys.argv)>4 else 3000
S=setup(n,ch,h); fam=families(S['m'],S['Ks']); al=S['abig']; dim=len(al); yh=S['yh']
rng=np.random.default_rng(7)
act=[k for k in range(dim) if al[k]>0]
def minimal(c):
    # drop units while staying bad (greedy, random order)
    for k in rng.permutation(dim):
        while c[k]>0:
            c[k]-=1
            if good(S,c,fam): c[k]+=1; break
    return c
pool=set()
for k in act:
    e=np.eye(dim)[k]; t=thresh(S,e,fam)
    if np.ceil(t)<=al[k]: pool.add(tuple(minimal(np.ceil(t)*e)))
for it in range(NP):
    sz=rng.integers(1,6); sup=rng.choice(act,size=min(sz,len(act)),replace=False)
    d=np.zeros(dim); d[sup]=rng.random(len(sup))*al[sup]
    if rng.random()<0.3: d+=al*rng.random()*0.05
    t=thresh(S,d,fam); c=np.minimum(np.ceil(t*d),al)
    if good(S,c,fam): continue
    pool.add(tuple(minimal(c)))
pool=[np.array(p) for p in pool]; A=np.array(pool).T; P=len(pool)
from scipy.optimize import linprog
lp=linprog(-np.ones(P),A_ub=A,b_ub=al,bounds=(0,None),method="highs"); print("LP relaxation over the integer pool:", -lp.fun)
res=milp(c=-np.ones(P), constraints=[LinearConstraint(A,-np.inf,al)], integrality=np.ones(P), bounds=Bounds(0,yh),
         options={'time_limit':120})
np.save(f"pool_{n}_{h}.npy",A); np.save(f"duals_{n}_{h}.npy",-lp.ineqlin.marginals)
print("pool",P,'max bad fibres',-res.fun,'need',yh, res.message)
for p in np.nonzero(res.x>0.5)[0]:
    print('  x=%d'%round(res.x[p]), {S['Ks'][k]:int(v) for k,v in enumerate(pool[p]) if v})
