"""Brief 134: composite e (all e = 3 mod 4) up to 1e5 -- calibration of S against MJ (Jacobi), Mfull (all real chars),
MT (MJ restricted to divisors d >= e-1) and the per-prime lower bound LB, by e bucket; per-prime totals."""
import sys
B=['[3,100)','[100,300)','[300,1e3)','[1e3,3e3)','[3e3,1e4)','[1e4,3e4)','[3e4,1e5)']
for f in sys.argv[1:]:
    R=[]
    for l in open(f):
        x=l.split('\t'); v=list(map(float,x[1:])); R.append([v[5*b:5*b+5] for b in range(7)])
    print(f"== {f}: {len(R)} primes; per bucket: sum S / sum MJ / sum Mfull / sum MT / sum LB, ratio S/MT; primes with S_bucket = 0; min over primes of MT")
    for b in range(7):
        s=[r[b] for r in R]; tS=sum(x[0] for x in s); tJ=sum(x[1] for x in s); tF=sum(x[2] for x in s); tL=sum(x[3] for x in s); tT=sum(x[4] for x in s)
        if tJ==0: continue
        print(f"  e in {B[b]:10s}: S {tS:8.0f}  MJ {tJ:9.1f}  Mfull {tF:9.1f}  MT {tT:9.1f}  LB {tL:7.1f}  S/MJ {tS/tJ:.3f} S/MT {tS/tT:.3f};  S=0 for {sum(1 for x in s if x[0]==0)} primes; min MT {min(x[4] for x in s):.2f}, min LB {min(x[3] for x in s):.2f}")
    tot=[(sum(r[b][0] for b in range(7)), sum(r[b][4] for b in range(7)), sum(r[b][3] for b in range(7))) for r in R]
    print(f"  all e <= 1e5: min S {min(t[0] for t in tot):.0f}, median S {sorted(t[0] for t in tot)[len(tot)//2]:.0f}; min MT {min(t[1] for t in tot):.1f}; min LB {min(t[2] for t in tot):.2f}, median LB {sorted(t[2] for t in tot)[len(tot)//2]:.2f}")
