import sys, math
Ts=[11,19,23,31,43,47,59,67,71,79,83,103]
def load(f):
    R=[]
    for line in open(f):
        x=line.split(); p=int(x[0]); v=list(map(float,x[1:]))
        R.append((p,[(v[3*i],v[3*i+1],v[3*i+2]) for i in range(len(Ts))]))
    return R
def auc(scores_pos, scores_neg):
    # P(score of a failing prime < score of a succeeding prime); ties 1/2
    allv=sorted([(s,1) for s in scores_pos]+[(s,0) for s in scores_neg])
    # rank-based
    n1=len(scores_pos); n0=len(scores_neg); r=0; i=0; rank=0
    ranks={}
    vals=[v for v,_ in allv]; 
    import bisect
    neg=sorted(scores_neg); tot=0.0
    for s in scores_pos:
        lo=bisect.bisect_left(neg,s); hi=bisect.bisect_right(neg,s)
        tot+= (len(neg)-hi) + 0.5*(hi-lo)
    return tot/(n1*n0) if n1*n0 else float('nan')
H=load(sys.argv[1])
print("file",sys.argv[1],"n =",len(H))
print("T  fail%  E[S]  E[M*]  E[M0]  E[S]/E[M*]  E[S]/E[M0]  pred_fail(exp(-M*))%  pred_fail(exp(-M0*c))%  AUC(M*)  AUC(M0)  var(S)/E[S]")
for i,T in enumerate(Ts):
    S=[r[1][i][0] for r in H]; M=[r[1][i][1] for r in H]; M0=[r[1][i][2] for r in H]
    n=len(H); fail=[j for j in range(n) if S[j]==0]; ok=[j for j in range(n) if S[j]>0]
    ES=sum(S)/n; EM=sum(M)/n; EM0=sum(M0)/n
    c=ES/EM0
    pf=sum(math.exp(-m) for m in M)/n; pf0=sum(math.exp(-c*m) for m in M0)/n
    a1=auc([M[j] for j in fail],[M[j] for j in ok]); a0=auc([M0[j] for j in fail],[M0[j] for j in ok])
    vs=sum((s-ES)**2 for s in S)/n
    print(f"{T:3d} {100*len(fail)/n:6.2f} {ES:6.2f} {EM:6.2f} {EM0:6.2f}  {ES/EM if EM else 0:6.3f}  {ES/EM0:6.3f}   {100*pf:6.2f}   {100*pf0:6.2f}   {a1:.3f}  {a0:.3f}  {vs/ES if ES else 0:.2f}")
