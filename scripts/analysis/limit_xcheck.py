# Brief 13 cross-check: limit_set dump vs profinite.hits (independent search from the family definitions).
# usage: python3 limit_xcheck.py p q J K dump j k B nsample   (run from a directory with profinite.py)
import sys, numpy as np, random
sys.path.insert(0,'.')
from profinite import Point, hits, verify
p,q,J,K,fn,j,k,B,ns=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),sys.argv[5],int(sys.argv[6]),int(sys.argv[7]),int(sys.argv[8]),int(sys.argv[9])
PJ,QK=p**J,q**K; c=np.fromfile(fn,dtype=np.uint16).reshape(PJ,QK)
m=sum(1<<(a*(K+1)+b) for a in range(j+1) for b in range(k+1))
cells=[(u,v) for u in range(p**j) if pow(u%p,(p-1)//2,p)==p-1 for v in range(q**k) if v%q]
random.seed(1); random.shuffle(cells); cells=cells[:ns] if ns else cells
agree=dis=miss=0; nver=0
for u,v in cells:
  pred=bool(c[u,v]&m)
  P=Point({p:u,q:v},T=1,prec={p:j,q:k})
  h=hits(P,B,first=True,ppow=None)
  found=bool(h)
  if found and nver<10: fam,par,mm,r=h[0]; assert verify(fam,par,mm,r); nver+=1
  if found==pred: agree+=1
  elif pred and not found: miss+=1
  else: dis+=1; print("DISAGREE: program says uncovered, direct search finds",u,v,h[0])
print(f"level ({j},{k}) cells {len(cells)}: agree {agree}, program-covered but not found within B={B}: {miss}, contradictions {dis}")
