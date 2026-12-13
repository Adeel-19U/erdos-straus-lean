# Brief 101: search for a counterexample to Lemma 4.10 (distinct moduli) OUTSIDE the Shearer region.
# Inside the region Shearer's lemma proves the bound, so only sets V with Z_V(1) > 0 but Z_V(lam) <= 0 for some
# lam in (0,1) can fail.  Exact max coverage via OR-Tools CP-SAT (status OPTIMAL required).
import sys, random, math
from fractions import Fraction as F
import sympy as sp
from ortools.sat.python import cp_model
lam=sp.symbols('lam')
def zcoeffs(V):            # coefficients of Z_V(lam) = sum_{S pairwise coprime} (-lam)^|S| / prod S
    c={}
    def rec(i,l,k,w):
        c[k]=c.get(k,0)+w
        for j in range(i,len(V)):
            if math.gcd(V[j],l)==1: rec(j+1,l*V[j],k+1,w*F(-1,V[j]))
    rec(0,1,0,F(1)); return [c.get(k,0) for k in range(max(c)+1)]
def region(V):
    c=zcoeffs(V); P=sp.Poly(list(reversed([sp.Rational(x.numerator,x.denominator) for x in c])),lam)
    return sum(c), P.count_roots(0,1)==0
def maxcov(V,N,tl=60):
    m=cp_model.CpModel(); x={}
    for i,d in enumerate(V):
        for a in range(d): x[i,a]=m.NewBoolVar('')
        m.AddExactlyOne([x[i,a] for a in range(d)])
    y=[m.NewBoolVar('') for r in range(N)]
    for r in range(N): m.AddBoolOr([x[i,r%d] for i,d in enumerate(V)]+[y[r].Not()])
    m.Add(x[0,0]==1)                # translation symmetry
    m.Maximize(sum(y)); s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=tl; s.parameters.num_workers=2
    st=s.Solve(m)
    cls=[next(a for a in range(d) if s.Value(x[i,a])) for i,d in enumerate(V)]
    return int(s.ObjectiveValue()), int(s.BestObjectiveBound()), st==cp_model.OPTIMAL, cls
if __name__=='__main__':
    random.seed(int(sys.argv[1])); its=int(sys.argv[2])
    Ns=[60,72,84,90,120,144,180,240,252,360,420,720]
    tested=viol=0; seen=set()
    for it in range(its):
        N=random.choice(Ns); D=[d for d in range(2,N+1) if N%d==0]
        k=random.randint(5,min(16,len(D))); V=tuple(sorted(random.sample(D,k)))
        L=math.lcm(*V)
        if V in seen: continue
        seen.add(V); z1,inreg=region(V)
        if inreg or z1<=0: continue
        best,ub,opt,cls=maxcov(V,L)
        tested+=1; bound=(1-z1)*L
        flag = best>bound
        if flag or not opt: print(("VIOLATION" if flag else "notopt"),V,"L",L,"cov",best,"ub",ub,"bound",bound,"classes",cls,flush=True)
        viol+=flag
    print("outside-region sets tested:",tested,"violations:",viol)
