"""Brief 124 §2b: is the union's deficit a local (small-prime) effect? Exact stratified-permutation test with finer
strata (p mod 840 x p mod q for more q), plus the failure rate by size band."""
import numpy as np
rng=np.random.default_rng(7)
A=np.loadtxt('/tmp/ch1e9.txt',dtype=np.int64,usecols=(0,1,2))
sel=A[:,1]==1; p=A[sel,0]; mask=A[sel,2]
F=np.stack([((mask>>(m-1))&1)==0 for m in range(1,13)],axis=1)   # Phi6 never fires on hard p: dropped
band=np.digitize(np.log10(p),[6,7,8])
def test(key,label,nperm=30):
    n=len(p); obs=F.all(axis=1).sum(); null=[]
    for r in range(nperm):
        G=np.empty_like(F)
        for i in range(12):
            o=np.lexsort((rng.random(n),key)); base=np.lexsort((np.arange(n),key))
            G[base,i]=F[o,i]
        null.append(G.all(axis=1).sum())
    null=np.array(null); nstr=len(np.unique(key))
    print("%-34s strata %7d  obs %d  null %.1f +- %.1f  obs/null %.3f"%(label,nstr,obs,null.mean(),null.std(),obs/null.mean()))
k=p%840*4+band
test(k,"p mod 840, band")
for qs in ([11],[11,13],[11,13,17],[11,13,17,19],[11,13,17,19,23]):
    k=p%840*4+band
    for q in qs: k=k*q+p%q
    test(k,"p mod 840, band, mod "+",".join(map(str,qs)))
print("union failure by size band (hard p):")
for b,lab in enumerate(["<1e6","1e6-1e7","1e7-1e8","1e8-1e9"]):
    s=band==b; print("  %-8s n=%8d  union fails %5d  (%.4f%%)  mean single-chart fail %.3f"%(lab,s.sum(),F[s].all(axis=1).sum(),100*F[s].all(axis=1).mean(),F[s].mean()))
