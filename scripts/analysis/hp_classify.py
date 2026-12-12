# Brief 22, part 1: for every prime 11 <= l <= LMAX, split the non-residues mod l into
#   G (one witness, ab <= 6l, any l: paper), W (xi_l(s) in no witness class: paper + computed), P (the rest),
# and compare with S_l. For s in P: the witness covering of U(l,s) at a ladder of moduli (none found), and an
# explicit point of U(l,s) with no witness of ab <= BP (computed, exhaustive in ab).
# Writes notes/hard-primes-data/classes.json and gtab.txt (G tables up to QMAX and W for l <= LMAX, for hp_check.c).
# usage: python3 hp_classify.py [LMAX=61] [QMAX=10000] [BP=1000000]      (needs ./hp_point built; ~3 min)
import sys, json, random
import numpy as np
from hp_sets import *
from hp_cover import cover_np
LMAX=int(sys.argv[1]) if len(sys.argv)>1 else 61
QMAX=int(sys.argv[2]) if len(sys.argv)>2 else 10000
BP=int(sys.argv[3]) if len(sys.argv)>3 else 10**6
OUT=os.path.join(HERE,'..','..','notes','hard-primes-data')
def ladder(l):
    L=[[(2,3),(3,1),(5,1),(7,1),(l,1)],[(2,5),(3,2),(5,2),(7,1),(l,1)],[(2,5),(3,2),(5,2),(7,2),(l,2)]]
    if l>11: L.append([(2,5),(3,2),(5,2),(7,2),(11,1),(l,2)])
    return L
rng=random.Random(2026)
res={}
for l in [q for q in primes_upto(LMAX) if q>=11]:
    NR=[s for s in range(1,l) if not qr(s,l)]
    g=G(l); w=W(l); P=[s for s in NR if s not in g and s not in w]
    assert set(g)<=set(NR), "G contains a residue"     # paper: impossible
    assert not set(g)&set(w)
    # G: the single witness covers U(l,s) already at 840 l (check)
    for s in g:
        N,R,who,Wt=cover_np([(2,3),(3,1),(5,1),(7,1),(l,1)],l,s)
        assert (who>=0).all() and max(Wt[i][0] for i in set(who.tolist()))<=g[s][0]
    rec=dict(NR=NR,S=S(l),G={s:list(v) for s,v in sorted(g.items())},W=w,P={})
    for s in P:
        lad=[]
        for pe in ladder(l):
            N,R,who,Wt=cover_np(pe,l,s); lad.append([N,len(R),int((who<0).sum())])
        # uncovered region at the second rung, by residue mod 5 and 7
        N,R,who,Wt=cover_np(ladder(l)[1],l,s); U=R[who<0]
        reg={q:{int(x):round(float(np.mean(U%q==x)/max(np.mean(R%q==x),1e-9)*np.mean(who<0)),2)
                for x in sorted(set((R%q).tolist()))} for q in (5,7)}
        # explicit point with no witness of ab <= BP
        pt=None
        for _ in range(400):
            cand=[rand_point(l,s,rng) for _ in range(8)]
            v=xpoint(cand,100000)
            z=[c for c,x in zip(cand,v) if x==0]
            for c in z:
                if xpoint([c],BP)[0]==0: pt=c; break
            if pt: break
        rec['P'][s]=dict(ladder=lad,unc_share_by_res=reg,point=str(pt[0]) if pt else None,
                         point_primes=pt[1] if pt else None,B=BP)
    res[l]=rec
    print(f"l={l}: |NR|={len(NR)} G={sorted(g)} W={w} P={P} S={rec['S']}  S==W:{rec['S']==w}  S<=W+P:{set(rec['S'])<=set(w)|set(P)}",flush=True)
os.makedirs(OUT,exist_ok=True)
json.dump(res,open(os.path.join(OUT,'classes.json'),'w'),indent=1)
with open(os.path.join(OUT,'gtab.txt'),'w') as f:
    for q in primes_upto(QMAX):
        if q<11: continue
        for s,(ab,a,b,e,kind) in sorted(G(q).items()): f.write(f"G {q} {s} {a} {b} {e} {kind}\n")
    for l in res:
        for s in res[l]['W']: f.write(f"W {l} {s}\n")
