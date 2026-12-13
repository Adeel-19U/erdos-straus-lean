"""Brief 134 analysis of k5 output: failure frontier (largest M* with S = 0), Poisson tail, composite e, general a."""
import math, sys
Ts=[11,19,23,31,43,47,59,67,71,79,83,103]
def load(f):
    R=[]
    for line in open(f):
        x=line.split('\t'); p=int(x[0]); e1p=int(x[1]); mf=float(x[2]); egp=int(x[3]); mg=float(x[4]); e1a=int(x[5]); mj=float(x[6]); mfu=float(x[7])
        v=list(map(float,x[8:])); R.append(dict(p=p,e1p=e1p,mf=mf,egp=egp,mg=mg,e1a=e1a,mj=mj,mfu=mfu,cum=[(v[2*i],v[2*i+1]) for i in range(len(Ts))]))
    return R
files=sys.argv[1:]
for f in files:
    R=load(f); n=len(R)
    def top(key,k=3):
        s=sorted(R,key=lambda r:-r[key])[:k]; return ", ".join(f"{r[key]:.2f} (p={r['p']}, e={r['e1p'] if key=='mf' else r['egp'] if key=='mg' else r['e1a']})" for r in s)
    print(f"== {f}: n={n}")
    print(f"  a=1, prime e: no witness <= EMAX: {sum(r['e1p']<0 for r in R)}; max e1 {max(r['e1p'] for r in R)}; largest M* with S=0 (M*_fail): {top('mf')}")
    print(f"     M*_fail >= 15: {sum(r['mf']>=15 for r in R)}; >= 10: {sum(r['mf']>=10 for r in R)}; >= 8: {sum(r['mf']>=8 for r in R)}; median {sorted(r['mf'] for r in R)[n//2]:.2f}")
    print(f"  general a, prime e: max e {max(r['egp'] for r in R)}; largest Mg with Sg=0: {top('mg')}")
    print(f"  a=1, all e=3 mod 4 (composite too), Jacobi main term: max e {max(r['e1a'] for r in R)}; largest M^J with S=0: {top('mj')}; with full real part: max {max(r['mfu'] for r in R):.2f}")
    # Poisson tail at each T for M*>4 and M*>8
    out=[]
    for i,T in enumerate(Ts):
        for thr in (4,8):
            big=[r['cum'][i] for r in R if r['cum'][i][1]>thr]
            if big:
                obs=sum(1 for s,m in big if s==0); exp_=sum(math.exp(-m) for s,m in big)
                out.append((T,thr,len(big),obs,exp_))
    print("  P(S_T=0 | M*_T>thr): T thr n observed expected-Poisson ratio")
    for T,thr,nb,o,e in out:
        if T in (11,19,31,47,103): print(f"    T={T:3d} >{thr}: n={nb:6d} obs {o:5d} Poisson {e:8.2f} ratio {o/e if e>0 else float('nan'):.2f}")
    # unbiasedness
    for i,T in enumerate(Ts):
        if T in (11,31,103):
            sS=sum(r['cum'][i][0] for r in R); sM=sum(r['cum'][i][1] for r in R); print(f"  T={T}: E[S]/E[M*] = {sS/sM if sM else float('nan'):.3f}")
