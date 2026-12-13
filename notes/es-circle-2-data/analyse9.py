# Brief 119 (3): statistics of the Type II a=1 representation count f(n) = #{(k,e,m): n = 4kem-4k-e}
# and of its large-witness parts (min(k,e) >= n^theta), for hard primes, control primes and squares in [9e8,1e9).
import math, sys, glob
def load(fs):
    R=[]
    for f in fs:
        for line in open(f):
            x=line.split(); R.append([int(t) for t in x])
    return R
sets={'hard':load(['hp00.out','hp01.out']),'ctrl':load(['ctrl9.out']),'sq':load(['sq9.out'])}
H9=40.6+0.146*(math.log(2.5e8)**2-math.log(2.5e7)**2)   # extrapolated local main term (heuristic)
print('H(1e9) extrapolated from Brief 114 H(1e6..1e8): %.1f'%H9)
print('%-5s %7s | %-34s | %s'%('set','N','all solutions: mean var/mean min #0','theta 0.2/0.25/0.3: mean (#0, Poisson #0)'))
for name,R in sets.items():
    N=len(R); row=[]
    for col in range(1,5):
        v=[r[col] for r in R]; m=sum(v)/N; var=sum((x-m)**2 for x in v)/N; z=sum(1 for x in v if x==0)
        row.append((m,var/m if m else 0,min(v),z,N*math.exp(-m)))
    a=row[0]; s='%7.2f %6.2f %4d %5d'%(a[0],a[1],a[2],a[3])
    t=' '.join('%6.2f (%d, %.1f)'%(r[0],r[3],r[4]) for r in row[1:])
    print('%-5s %7d | %-34s | %s'%(name,N,s,t))
h=sets['hard']; c=sets['ctrl']
print('hard/ctrl mean ratio: all %.3f'%( (sum(r[1] for r in h)/len(h))/(sum(r[1] for r in c)/len(c)) ),
      ' theta=0.25 %.3f'%((sum(r[3] for r in h)/len(h))/(sum(r[3] for r in c)/len(c))))
print('hard/H9 %.3f  ctrl/H9 %.3f'%(sum(r[1] for r in h)/len(h)/H9, sum(r[1] for r in c)/len(c)/H9))
# distribution tail: fraction of hard primes with f <= mean/4
mh=sum(r[1] for r in h)/len(h); print('hard primes with f <= mean/4: %d; min f attained by'%sum(1 for r in h if r[1]<=mh/4), (lambda mn:[r[0] for r in h if r[1]==mn][:5])(min(x[1] for x in h)))
