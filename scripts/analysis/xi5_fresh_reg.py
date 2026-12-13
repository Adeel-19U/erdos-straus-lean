# Regulator of the order Z[theta_k], theta = (T + sqrt(D))/2, T = 4k - tau - 1, D = T^2 - 4 tau,
# via the CF period of the reduced number theta (Q0 = 2, P0 = T). log eps = sum of log complete quotients.
import math, sys
tau=int(sys.argv[1]); K1,K2=int(sys.argv[2]),int(sys.argv[3])
def reg(D,P0,Q0):
    sD=math.isqrt(D); P,Q=P0,Q0; seen={}; R=0.0; i=0
    while (P,Q) not in seen:
        seen[(P,Q)]=(i,R)
        z=(P+math.sqrt(D))/Q; a=(P+sD)//Q
        R+=math.log(z); P=a*Q-P; Q=(D-P*P)//Q; i+=1
    i0,R0=seen[(P,Q)]; return i-i0, R-R0
small=0; tot=0; rows=[]
for k in range(K1,K2+1):
    T=4*k-tau-1; D=T*T-4*tau
    if math.isqrt(D)**2==D: continue
    # bring theta to reduced form: theta itself is reduced (theta>1, -1<conj<0) for T large
    L,R=reg(D,T,2); tot+=1
    rows.append((k,L,R,R/math.log(D),R/math.sqrt(D)))
    if R<=3*math.log(D): small+=1
print("k range",K1,K2,"count",tot,"with log eps <= 3 log D:",small)
import collections
print("log eps / log D: quantiles", [round(sorted(r[3] for r in rows)[int(q*(len(rows)-1))],2) for q in (0,.1,.25,.5,.75,.9,1)])
print("log eps / sqrt D: quantiles", [round(sorted(r[4] for r in rows)[int(q*(len(rows)-1))],3) for q in (0,.1,.25,.5,.75,.9,1)])
print("small-regulator k (first 30):",[r[0] for r in rows if r[3]<=3][:30])
print("k mod 5 among small:",collections.Counter(r[0]%5 for r in rows if r[3]<=3))
