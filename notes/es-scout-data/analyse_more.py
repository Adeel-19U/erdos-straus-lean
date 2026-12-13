"""Calibration of S against M* (Poisson), consistency with Brief 60's e1, decade drift, and the C1 summary."""
import math, statistics as st
Ts=[11,19,23,31,43,47,59,67,71,79,83,103]
def isp(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
def load(f):
    R={}
    for line in open(f):
        x=line.split(); v=list(map(float,x[1:])); R[int(x[0])]=[(v[3*i],v[3*i+1],v[3*i+2]) for i in range(len(Ts))]
    return R
H=load('k4-hard-1e9.tsv')
print("== C2 calibration, 50,065 hard primes in [1e9,1.1e9) (every 3rd), prime e = 3 mod 4 <= T ==")
for i,T in enumerate(Ts[:5]):
    rows=list(H.values()); S=[r[i][0] for r in rows]; M=[r[i][1] for r in rows]; n=len(rows)
    f0=sum(1 for j in range(n) if S[j]==0 and M[j]<1e-9); fp=sum(1 for j in range(n) if S[j]==0 and M[j]>1e-9)
    print(f"T={T}: fails {f0+fp} (pure R, M*=0: {f0}; subset, M*>0: {fp}); max M* among fails {max([M[j] for j in range(n) if S[j]==0]):.2f}")
    for lo,hi in [(0,0.5),(0.5,1),(1,2),(2,3),(3,5),(5,8),(8,1e9)]:
        J=[j for j in range(n) if lo<M[j]<=hi]
        if J: print(f"   M* in ({lo},{hi}]: n={len(J):6d} observed P(S=0) {sum(1 for j in J if S[j]==0)/len(J):.4f}   Poisson mean exp(-M*) {sum(math.exp(-M[j]) for j in J)/len(J):.4f}")
print("\n== consistency with Brief 60 e1 (hardest primes); S uses prime e only ==")
for fn,meta in [('k4-e1ge39.tsv','../he-records-data/e1-ge39-below-1e10.tsv'),('k4-top200.tsv','../he-records-data/top200.tsv')]:
    G=load(fn); e1={int(l.split('\t')[0]):int(l.split('\t')[2]) for l in list(open(meta))[1:]}
    bad=comp=0; fails=[]
    for p,row in G.items():
        for i,T in enumerate(Ts):
            S,M,_=row[i]
            if S>0 and T<e1[p]: bad+=1
            if S==0 and T>=e1[p]: 
                if isp(e1[p]): bad+=1
                else: comp+=1
            if S==0: fails.append(M)
    fails.sort(); m103=[r[11][1] for r in G.values()]
    print(f"{fn}: {len(G)} primes; contradictions with e1: {bad}; S=0 above a composite e1 (expected): {comp}; failing cells {len(fails)}, max M* {fails[-1]:.2f}, median {fails[len(fails)//2]:.2f}; median M*_103 {st.median(m103):.2f}")
print("random hard 1e9: median M*_103 %.2f" % st.median([r[11][1] for r in H.values()]))
print("\n== decade drift (prime e <= T): fails / max M* among fails / P(S=0 | M*>4) observed vs Poisson ==")
for d in [6,7,8,9]:
    G=list(load(f'k4-dec-1e{d}.tsv').values()); out=[]
    for i,T in enumerate(Ts[:6]):
        fl=[r[i][1] for r in G if r[i][0]==0]; big=[r[i] for r in G if r[i][1]>4]
        out.append(f"T{T}: {len(fl)}/{max(fl) if fl else 0:.1f}/{sum(1 for s,m,_ in big if s==0)/max(1,len(big)):.4f} v {sum(math.exp(-m) for s,m,_ in big)/max(1,len(big)):.4f}")
    print(f"[1e{d},2e{d}) n={len(G)}  "+" | ".join(out))
sq=load('k4-sq-1e9.tsv'); nz=sum(1 for r in sq.values() for (S,M,_) in r if S!=0 or M>1e-9)
print(f"\n== squares s^2 in [1e9,2e9), gcd(s,210)=1: {len(sq)} squares, nonzero (S or M*) entries: {nz}")
print("\n== C1 (seed = least prime non-residue q0) ==")
for f in ['k1-hard-1e9.tsv','k1-top200.tsv']:
    R=[l.rstrip('\n').split('\t') for l in open(f)]
    none=[r for r in R if r[3]=='-1']; ok=[r for r in R if r[3]!='-1']
    ratio=[math.log(int(r[3]))/math.log(int(r[1])) for r in ok if int(r[3])>1]
    print(f"{f}: n={len(R)}; no seeded witness with e<=20000: {len(none)} ({100*len(none)/len(R):.1f}%); seeded e > q0^2: {sum(1 for r in ok if int(r[3])>int(r[1])**2)}; max log e_seed/log q0 {max(ratio):.2f}")
    byq={}
    for r in R: byq.setdefault(int(r[1]),[0,0]); byq[int(r[1])][0]+=1; byq[int(r[1])][1]+= r[3]=='-1'
    print("   by q0 (count, no-seed):", ", ".join(f"{q}:{c}/{f_}" for q,(c,f_) in sorted(byq.items())))
