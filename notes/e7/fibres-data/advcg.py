"""Brief 138 (guide, float): integer adversary by column generation. Restricted master LP: max sum x_p s.t.
A x <= alpha(K+h), x >= 0, columns = minimal integer bad fibres. Pricing: with duals w, search integer bad c with
w.c < 1 (heuristic). Then a MILP on the final pool. LP >= y_h means even the fractional-over-integer relaxation
cannot certify; MILP >= y_h exhibits an adversary against per-fibre Theorem B."""
import sys, time, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from explore import *
n=int(sys.argv[1]); ch=read_opt(sys.argv[2]); h=int(sys.argv[3]); TL=float(sys.argv[4]) if len(sys.argv)>4 else 400
S=setup(n,ch,h); fam=families(S['m'],S['Ks']); al=S['abig']; dim=len(al); yh=S['yh']
rng=np.random.default_rng(11); act=[k for k in range(dim) if al[k]>0]
def minimal(c, w):
    for k in np.argsort(-w*(c>0)):       # drop the most expensive units first
        while c[k]>0:
            c[k]-=1
            if good(S,c,fam): c[k]+=1; break
    return c
def master(pool):
    A=np.array(pool).T
    r=linprog(-np.ones(A.shape[1]),A_ub=A,b_ub=al,bounds=(0,None),method='highs')
    return -r.fun, -r.ineqlin.marginals
pool=[]
for k in act:
    e=np.eye(dim)[k]; t=thresh(S,e,fam)
    if np.ceil(t)<=al[k]: pool.append(minimal(np.ceil(t)*e, np.ones(dim)))
t0=time.time()
while time.time()-t0<TL:
    v,w=master(pool); found=0
    for it in range(60):
        sz=rng.integers(1,5)
        wk=np.array([w[k] if al[k]>0 else 1e9 for k in range(dim)])
        cand=[k for k in act]; p=1/(wk[cand]*al[cand]+1e-3); p/=p.sum()
        sup=rng.choice(cand,size=sz,replace=False,p=p)
        d=np.zeros(dim); d[sup]=rng.random(sz)/(wk[sup]+1e-6)
        t=thresh(S,d,fam); c=np.minimum(np.ceil(t*d),al)
        if good(S,c,fam): continue
        c=minimal(c,wk)
        if w@c<1-1e-9: pool.append(c); found+=1
    print(f'{time.time()-t0:6.0f}s LP={v:.4f} pool={len(pool)} new={found}',flush=True)
v,w=master(pool)
A=np.array(pool).T
res=milp(c=-np.ones(A.shape[1]),constraints=[LinearConstraint(A,-np.inf,al)],integrality=np.ones(A.shape[1]),bounds=Bounds(0,yh),options={'time_limit':240})
print('final LP',v,'MILP',-res.fun,'need',yh)
np.save(f'advpool_{n}_{h}.npy',A)
