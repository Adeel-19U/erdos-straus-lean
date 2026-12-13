# Exact feasibility: is there a covering with distinct moduli >1 all dividing N? (CP-SAT; a guide, not a proof)
import sys, time
from ortools.sat.python import cp_model
N=int(sys.argv[1]); tl=float(sys.argv[2])
D=[d for d in range(2,N+1) if N%d==0]
m=cp_model.CpModel(); x={}
for d in D:
    for r in range(d): x[d,r]=m.NewBoolVar('')
    m.AddExactlyOne(x[d,r] for r in range(d))
m.Add(x[D[0],0]==1)  # translation symmetry
for t in range(N):
    m.AddBoolOr([x[d,t%d] for d in D])
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
t0=time.time(); st=s.Solve(m)
print(N,len(D),"moduli",s.StatusName(st),round(time.time()-t0,1),"s")
