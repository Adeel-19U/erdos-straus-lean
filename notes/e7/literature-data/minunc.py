# Minimum number of uncovered residues in Z_M using one class for each divisor d>1 of M (CP-SAT). Guide only.
import sys
from ortools.sat.python import cp_model
M=int(sys.argv[1]); tl=float(sys.argv[2])
D=[d for d in range(2,M+1) if M%d==0]
m=cp_model.CpModel(); x={}
for d in D:
    for r in range(d): x[d,r]=m.NewBoolVar('')
    m.AddExactlyOne(x[d,r] for r in range(d))
m.Add(x[D[0],0]==1)
c=[m.NewBoolVar('') for t in range(M)]
for t in range(M): m.AddBoolOr([x[d,t%d] for d in D]+[c[t].Not()])
m.Maximize(sum(c))
s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
st=s.Solve(m)
print(M,s.StatusName(st),"uncovered >=",M-int(s.BestObjectiveBound()),"best found uncovered",M-int(s.ObjectiveValue()))
