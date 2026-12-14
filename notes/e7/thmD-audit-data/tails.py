# Independent check of the D^inf tail identities: for every index set, (sum of the real classes' scaled weights,
# enumerated one by one) + tail = exact scaled total of ALL classes (infinite geometric series, Fractions).
from fractions import Fraction
from itertools import product
def check(a, P, C):
    k=len(P); qh=2*3**a; q=[(p-1)*p**c for p,c in zip(P,C)]
    bad=0; n=0
    for K in product([0,1],repeat=k):
        for hub in (0,1):
            if not any(K) and not hub: continue
            # exact total density: hub' exponent f>=1 -> sum 3^-f = 1/2; prime exponent e>=1 -> 1/(p-1)
            tot=Fraction(1)
            if hub: tot*=Fraction(1,2)*qh
            for i in range(k):
                if K[i]: tot*=Fraction(q[i],P[i]-1)
            # real classes enumerated
            rng=[range(1,C[i]+1) if K[i] else [0] for i in range(k)]
            real=0
            for f in (range(1,a+1) if hub else [0]):
                for e in product(*rng):
                    w=(qh//3**f if hub else 1)
                    for i in range(k):
                        if K[i]: w*=q[i]//P[i]**e[i]
                    real+=w
            # tail formula from the report
            A=1;B=1
            for i in range(k):
                if K[i]: A*=P[i]**C[i]; B*=P[i]**C[i]-1
            tail = (3**a*A-(3**a-1)*B) if hub else (A-B)
            n+=1
            if real+tail!=tot: bad+=1
    return n,bad
for a,P,C in [(7,[5,7,11,13,17],[4,3,2,2,2]),(5,[5,7,11,13,17],[3,2,2,2,2]),(7,[5,7,11,13,17,10007],[4,3,2,2,2,1]),(2,[2,5],[3,1])]:
    print(a,P,C,check(a,P,C))
