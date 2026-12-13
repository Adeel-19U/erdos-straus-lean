"""Brief 138 (guide, float): exact-in-principle pricing by branch and bound. Given duals w, search integer c >= 0,
c <= alpha(K+h), with w.c < 1 and c bad. Down-closure of 'good' prunes a subtree when its top corner is good."""
import sys, time, numpy as np
from explore import *
n=int(sys.argv[1]); ch=read_opt(sys.argv[2]); h=int(sys.argv[3]); w=np.load(sys.argv[4]); LIM=int(sys.argv[5]) if len(sys.argv)>5 else 10**6
S=setup(n,ch,h); fam=families(S['m'],S['Ks']); al=S['abig']; dim=len(al)
order=[k for k in np.argsort(w) if al[k]>0]          # cheap coordinates last? branch on expensive first
order=sorted(order,key=lambda k:-w[k])
nodes=0; found=[]
def cap(k,r):
    if w[k]<=1e-12: return int(al[k])
    return int(min(al[k], np.floor((r-1e-12)/w[k])))
def dfs(i,c,r):
    global nodes
    nodes+=1
    if nodes>LIM: raise RuntimeError('limit')
    top=c.copy()
    for k in order[i:]: top[k]=cap(k,r)
    if good(S,top,fam): return
    if i==len(order):
        found.append(c.copy()); return
    k=order[i]
    for v in range(cap(k,r),-1,-1):
        c[k]=v; dfs(i+1,c,r-v*w[k])
        if len(found)>20: return
    c[k]=0
t=time.time()
try: dfs(0,np.zeros(dim),1.0)
except RuntimeError: print('node limit')
print('nodes',nodes,'bad with w.c<1 found',len(found),'time',time.time()-t)
for c in found[:5]: print(' w.c=%.4f'%(w@c),{S['Ks'][k]:int(v) for k,v in enumerate(c) if v})
