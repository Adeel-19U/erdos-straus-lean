"""Brief 124 §2: failure sets of the group-order charts (m p + 1, m = 1..12, and Phi_6) and their union,
against a stratified-permutation null (independence across charts, matched on p mod 840, 11, 13 and size band)."""
import numpy as np, sys
rng=np.random.default_rng(124)
A=np.loadtxt('/tmp/ch1e9.txt',dtype=np.int64,usecols=(0,1,2))
P6=np.loadtxt('/tmp/phi6.txt',dtype=np.int64,usecols=(0,1))
assert (A[:,0]==P6[:,0]).all()
p=A[:,0]; hard=A[:,1]==1; mask=A[:,2]
F=np.stack([((mask>>(m-1))&1)==0 for m in range(1,13)]+[P6[:,1]==0],axis=1)  # True = chart fails
names=['p+1']+['%dp+1'%m for m in range(2,13)]+['Phi6']
band=np.digitize(np.log10(p),[6,7,8])
strat=((p%840)*11+p%11)*13+p%13; strat=strat*4+band
def report(sel,label,nperm=50):
    f=F[sel]; s=strat[sel]; n=len(f)
    print("== %s: n = %d"%(label,n))
    print("chart   fail%%   "+"  ".join(""))
    for i,nm in enumerate(names): print("  %-6s %7.3f%%"%(nm,100*f[:,i].mean()))
    obs=f.all(axis=1).sum()
    # stratified permutation: shuffle each chart column independently inside each stratum
    order=np.argsort(s,kind='stable'); ss=s[order]; fo=f[order]
    bounds=np.flatnonzero(np.diff(ss))+1; starts=np.r_[0,bounds]; ends=np.r_[bounds,n]
    null=[]
    for r in range(nperm):
        g=np.empty_like(fo)
        for i in range(fo.shape[1]):
            col=fo[:,i].copy()
            # permute within strata via random keys
            key=ss*1.0+rng.random(n)
            g[:,i]=col[np.argsort(key,kind='stable')]
        null.append(g.all(axis=1).sum())
    null=np.array(null)
    # analytic expectation sum_s prod_i f_is
    exp=0.0
    for a,b in zip(starts,ends):
        exp+=(b-a)*np.prod(fo[a:b].mean(axis=0))
    print("  union of all 13 charts fails: observed %d (%.4f%%); independent-within-strata expectation %.1f; permutation null mean %.1f sd %.1f; obs/exp = %.3f"
          %(obs,100*obs/n,exp,null.mean(),null.std(),obs/exp))
    # pairwise lifts P(Fi&Fj)/(P(Fi)P(Fj)), stratified
    L=np.zeros((13,13))
    for i in range(13):
        for j in range(13):
            o=(fo[:,i]&fo[:,j]).sum(); e=0.0
            for a,b in zip(starts,ends):
                e+=(b-a)*fo[a:b,i].mean()*fo[a:b,j].mean()
            L[i,j]=o/e if e>0 else np.nan
    off=L[~np.eye(13,dtype=bool)]
    print("  pairwise joint-failure lift (obs/indep, stratified): min %.3f median %.3f max %.3f"%(np.nanmin(off),np.nanmedian(off),np.nanmax(off)))
    k=np.unravel_index(np.nanargmin(np.where(np.eye(13,dtype=bool),np.nan,L)),L.shape); print("   lowest pair",names[k[0]],names[k[1]],"%.3f"%L[k])
    k=np.unravel_index(np.nanargmax(np.where(np.eye(13,dtype=bool),np.nan,L)),L.shape); print("   highest pair",names[k[0]],names[k[1]],"%.3f"%L[k])
    # number of charts that fire
    nf=(~f).sum(axis=1); print("  charts firing: mean %.2f, min %d; histogram of 0..3:"%(nf.mean(),nf.min()),[(int((nf==t).sum())) for t in range(4)])
    return L
Lh=report(hard,"hard primes 10^3..10^9")
Lc=report(~hard,"control: every 3rd prime = 1 mod 24 outside Mordell's classes, 10^3..10^9")
np.savetxt('lift-hard.txt',Lh,fmt='%.3f',header=' '.join(names)); np.savetxt('lift-control.txt',Lc,fmt='%.3f',header=' '.join(names))
