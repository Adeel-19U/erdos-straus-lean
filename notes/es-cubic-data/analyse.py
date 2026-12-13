import numpy as np, glob, math, collections, sys
TH=[0.1,0.2,0.25,0.3,0.35,0.4]
# main term table
mt={}
for f in glob.glob('mt_*.txt'):
    L=open(f).read().split('\n'); h=L[0].split(); n=int(h[1])
    boxes={}
    for l in L[1:]:
        if l.strip(): i,j,v=l.split(); boxes[(int(i),int(j))]=float(v)
    mt[n]=(float(h[3]),[float(x) for x in h[5:11]],boxes)
ns=sorted(mt); lx=np.log(ns)
def H(n,t=None):
    ys=[mt[m][0] if t is None else mt[m][1][t] for m in ns]
    return float(np.interp(math.log(n),lx,ys))
def load(fs):
    rows=[]
    for f in fs:
        for l in open(f):
            a,_,b=l.partition('|'); a=a.split()
            bx={}
            for tok in b.split():
                ij,c=tok.split(':'); i,j=ij.split(','); bx[(int(i),int(j))]=int(c)
            rows.append((int(a[0]),int(a[1]),[int(x) for x in a[2:8]],bx))
    return rows
sets={'hard':load(sorted(glob.glob('hard_part0?.out'))),'ctrl':load(sorted(glob.glob('ctrl_part0?.out'))),'sq':load(['sq.out'])}
out=[]
def P(*a): s=' '.join(str(x) for x in a); print(s); out.append(s)
P('## totals by range: count / mean f / mean H / mean f/H / min f / #f=0 / dispersion var/mean')
bins=[(10**4,10**5),(10**5,10**6),(10**6,10**7),(10**7,5*10**7),(5*10**7,10**8)]
for name,R in sets.items():
    for lo,hi in bins:
        S=[r for r in R if lo<=r[0]<hi]
        if not S: continue
        f=np.array([r[1] for r in S]); h=np.array([H(r[0]) for r in S])
        P(f'{name:5s} [{lo:.0e},{hi:.0e}) N={len(S):6d} meanf={f.mean():7.2f} meanH={h.mean():6.2f} f/H={(f/h).mean():.3f} min={f.min():3d} zero={int((f==0).sum())} disp={f.var()/f.mean() if f.mean() else 0:.2f}')
P('')
P('## large witnesses: min(k,e) >= n^theta, n in [5e7,1e8): mean count / H_theta / #zero / Poisson-expected #zero / min')
for name in ['hard','ctrl']:
    S=[r for r in sets[name] if 5*10**7<=r[0]<10**8]
    for t,th in enumerate(TH):
        c=np.array([r[2][t] for r in S]); h=np.array([H(r[0],t) for r in S])
        P(f'{name:5s} theta={th:.2f} N={len(S)} mean={c.mean():6.3f} H={h.mean():6.3f} ratio={c.mean()/h.mean():.3f} zero={int((c==0).sum())} poisson0={np.exp(-c.mean())*len(S):.1f} negbin-ish disp={c.var()/c.mean():.2f} min={c.min()}')
P('')
P('## per e-box (j: e in [2^j,2^{j+1}), summed over all k-boxes), n in [5e7,1e8): hard mean, ctrl mean, H(1e8), hard/H, ctrl/H')
Hb=mt[100000001][2]
for j in range(1,26):
    hs=[sum(v for (i,jj),v in r[3].items() if jj==j) for r in sets['hard'] if 5*10**7<=r[0]<10**8]
    cs=[sum(v for (i,jj),v in r[3].items() if jj==j) for r in sets['ctrl'] if 5*10**7<=r[0]<10**8]
    hb=sum(v for (i,jj),v in Hb.items() if jj==j)
    if hb==0: continue
    P(f'e-box j={j:2d} hard={np.mean(hs):.4f} ctrl={np.mean(cs):.4f} H={hb:.4f} hard/H={np.mean(hs)/hb:.3f} ctrl/H={np.mean(cs)/hb:.3f}')
P('')
P('## per k-box (i), same')
for i in range(0,25):
    hs=[sum(v for (ii,j),v in r[3].items() if ii==i) for r in sets['hard'] if 5*10**7<=r[0]<10**8]
    cs=[sum(v for (ii,j),v in r[3].items() if ii==i) for r in sets['ctrl'] if 5*10**7<=r[0]<10**8]
    hb=sum(v for (ii,j),v in Hb.items() if ii==i)
    if hb==0: continue
    P(f'k-box i={i:2d} hard={np.mean(hs):.4f} ctrl={np.mean(cs):.4f} H={hb:.4f} hard/H={np.mean(hs)/hb:.3f} ctrl/H={np.mean(cs)/hb:.3f}')
P('')
# fewest solutions among hard primes
S=sorted(sets['hard'],key=lambda r:(r[1]/H(r[0])))[:10]
P('## hard primes with the smallest f/H (n, f, H, counts min(k,e)>=n^0.25)')
for r in S: P(r[0],r[1],round(H(r[0]),2),r[2][2])
open('summary.txt','w').write('\n'.join(out)+'\n')
