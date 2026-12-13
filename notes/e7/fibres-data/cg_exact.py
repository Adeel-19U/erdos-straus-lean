"""Brief 138 (guide, float): column generation for the integer adversary with branch-and-bound pricing.
Master: max sum x s.t. A x <= alpha(K+h), x >= 0 over minimal integer bad fibres. Pricing: B&B over integer
c <= alpha with w.c < 1 - eps (down-closure prune). Converged LP value V: if V < y_h, the duals w give a
certificate (every integer bad fibre has w.c >= 1, and w.alpha = V < y_h); if V >= y_h, no linear certificate."""
import sys, time, numpy as np
from scipy.optimize import linprog
from explore import *
n=int(sys.argv[1]); ch=read_opt(sys.argv[2]); h=int(sys.argv[3]); A0=np.load(sys.argv[4]) if len(sys.argv)>4 and sys.argv[4]!='-' else None
TL=float(sys.argv[5]) if len(sys.argv)>5 else 900
S=setup(n,ch,h); fam=families(S['m'],S['Ks']); al=S['abig']; dim=len(al); yh=S['yh']; EPS=1e-7
def minimal(c,w):
    for k in np.argsort(-(w+1e-9)*(c>0)):
        lo,hi=0,int(c[k])          # smallest value of c[k] keeping c bad (bisection; badness up-closed)
        while lo<hi:
            mid=(lo+hi)//2; c[k]=mid
            if good(S,c,fam): lo=mid+1
            else: hi=mid
        c[k]=lo
    return c
def price(w, maxfound=30):
    order=sorted([k for k in range(dim) if al[k]>0],key=lambda k:-w[k]); found=[]
    def cap(k,r): return int(al[k]) if w[k]<=1e-12 else int(min(al[k],np.floor((r-EPS)/w[k])))
    def dfs(i,c,r):
        top=c.copy()
        for k in order[i:]: top[k]=cap(k,r)
        if good(S,top,fam): return
        if i==len(order): found.append(c.copy()); return
        k=order[i]
        for v in range(cap(k,r),-1,-1):
            c[k]=v; dfs(i+1,c,r-v*w[k])
            if len(found)>=maxfound: return
        c[k]=0
    dfs(0,np.zeros(dim),1.0); return found
pool=[A0[:,j] for j in range(A0.shape[1])] if A0 is not None else []
for k in range(dim):
    if al[k]>0:
        c=al*0; c[k]=al[k]
        if not good(S,c,fam): pool.append(minimal(c,np.ones(dim)))
t0=time.time()
for it in range(400):
    A=np.array(pool).T
    lp=linprog(-np.ones(A.shape[1]),A_ub=A,b_ub=al,bounds=(0,None),method='highs'); V=-lp.fun; w=-lp.ineqlin.marginals
    f=price(w)
    if it%5==0 or not f: print(f'it {it} {time.time()-t0:.0f}s LP={V:.4f} pool={len(pool)} priced={len(f)}',flush=True)
    if not f: break
    seen=set(map(tuple,pool))
    for c in f:
        c=minimal(c,w)
        if tuple(c) not in seen and w@c<1-EPS: pool.append(c); seen.add(tuple(c))
    if time.time()-t0>TL: print('time limit'); break
np.save(f'cg_w_{n}_{h}.npy',w); np.save(f'cg_pool_{n}_{h}.npy',np.array(pool).T)
print('final LP',V,'need',yh,'w.alpha',w@al)
