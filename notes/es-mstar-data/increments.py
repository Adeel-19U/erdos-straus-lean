"""Increment test: among primes with S_T0 = 0, is P(S_T1 = 0) ~ exp(-(M*_T1 - M*_T0))?  Removes the selection on small e."""
import math, sys
Ts=[11,19,23,31,43,47,59,67,71,79,83,103]
for f in sys.argv[1:]:
    rows=[l.split('\t') for l in open(f)]
    for T0,T1 in [(31,103),(47,103),(19,47)]:
        i0,i1=Ts.index(T0),Ts.index(T1); C=[]
        for x in rows:
            v=list(map(float,x[8:])); S0,M0=v[2*i0],v[2*i0+1]; S1,M1=v[2*i1],v[2*i1+1]
            if S0==0: C.append((S1==0, M1-M0))
        out=[]
        for lo,hi in [(0,2),(2,4),(4,6),(6,8),(8,99)]:
            J=[c for c in C if lo<c[1]<=hi]
            if J: out.append(f"dM*({lo},{hi}]: n={len(J)} obs={sum(c[0] for c in J)} Pois={sum(math.exp(-c[1]) for c in J):.1f}")
        print(f"{f} S_{T0}=0 (n={len(C)}), T1={T1}: "+" | ".join(out))
