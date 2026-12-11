import json, itertools, sys
EXC=[1,121,169,289,361,529]; qs=[11,13,17,19,23,29,31,37,41,43]
F={q:{f['r'] for f in json.load(open(f'f{q}.json'))} for q in qs}
# For each q and each hard class e, which residues t mod q make n covered (n ≡ e mod 840, n ≡ t mod q)?
good={}
for q in qs:
    for e in EXC:
        s=set()
        for t in range(q):
            # residue mod 840q with r%840==e, r%q==t
            r=next(r for r in range(e, 840*q, 840) if r%q==t)
            if t==0 or r in F[q]: s.add(t)
        good[(q,e)]=s
tot=cov=0
for e in EXC:
    frac_uncov=1.0
    for q in qs: frac_uncov*= 1-len(good[(q,e)])/q
    print(e, "uncovered fraction within class:", round(frac_uncov,4))
    tot+=1; cov+=1-frac_uncov
print("overall covered fraction of hard classes:", round(cov/tot,4))
