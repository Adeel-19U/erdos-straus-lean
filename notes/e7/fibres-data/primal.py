"""Brief 138 (guide): adversary primal over integer bad fibres: unit killers ceil(t*e_k) and rounded spread point."""
import sys, numpy as np
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
from explore import *
n=int(sys.argv[1]); ch=read_opt(sys.argv[2]); h=int(sys.argv[3])
S=setup(n,ch,h); fam=families(S['m'],S['Ks']); cbar=S['abig']/S['yh']; dim=len(cbar); yh=S['yh']
pool=[]
for k in range(dim):
    e=np.eye(dim)[k]; t=thresh(S,e,fam); c=np.ceil(t*1.0000001)*e
    if good(S,c,fam) or c[k]>S["abig"][k]: continue
    pool.append(c)
A=np.array(pool).T  # dim x P
# integer program: x_p = number of fibres of type p (integer), sum x >= yh, A x <= alpha ; feasibility -> adversary
P=A.shape[1]
res=milp(c=np.ones(P), constraints=[LinearConstraint(A, -np.inf, S['abig'])], integrality=np.ones(P), bounds=Bounds(0,np.inf),)
# maximise number of killed fibres instead
res=milp(c=-np.ones(P), constraints=[LinearConstraint(A, -np.inf, S['abig'])], integrality=np.ones(P), bounds=Bounds(0,1e4))
print('unit killers only: max fibres killed', -res.fun, 'need', yh)
for p in np.nonzero(res.x>0.5)[0]: K=int(np.nonzero(pool[p])[0][0]); print("  K",S["Ks"][K],"size",pool[p][K],"budget",S["abig"][K],"x",res.x[p])
