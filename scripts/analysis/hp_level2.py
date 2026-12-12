# Brief 22, part 2: two-level hard sets. For l in LS and every s in NR_l \ G_l (hard at l), and each of the next NX
# primes l2 > l and each non-residue s2 mod l2, classify the set
#   U(l,s; l2,s2) = {n = 1 mod 8, 1 mod 3, QR mod 5, 7 (and every other prime < l2), n = s mod l, n = s2 mod l2}:
#   'G'  s2 in G_{l2}: one witness with ab <= 6 l2 covers it (paper);
#   'J'  covered jointly by witness classes with 4ab | 2^5 3^2 5^2 7 l l2, using l and l2 (computed, exhaustive);
#   'H'  not covered at that modulus (share of classes left).
# usage: python3 hp_level2.py 11,13,17,19,23,29,31 5  > writes notes/hard-primes-data/level2.json   (~5 min)
import sys, json
from hp_sets import *
from hp_cover2 import cover
LS=[int(x) for x in sys.argv[1].split(',')]; NX=int(sys.argv[2])
out={}
for l in LS:
    Gl=G(l); hard=[s for s in range(1,l) if not qr(s,l) and s not in Gl]
    for l2 in [q for q in primes_upto(400) if q>l][:NX]:
        G2=G(l2)
        for s in hard:
            for s2 in range(1,l2):
                if qr(s2,l2): continue
                key=f"{l},{s},{l2},{s2}"
                if s2 in G2: out[key]=['G',G2[s2][0]]; continue
                N,R,who,Wt=cover([(2,5),(3,2),(5,2),(7,1),(l,1),(l2,1)],{l:s,l2:s2})
                if (who>=0).all(): out[key]=['J',max(Wt[i][0] for i in set(who.tolist()))]
                else: out[key]=['H',round(float((who<0).mean()),3)]
        c={t:sum(1 for k,v in out.items() if k.startswith(f"{l},") and k.split(',')[2]==str(l2) and v[0]==t) for t in 'GJH'}
        print(f"l={l} -> l2={l2}: {c}",flush=True)
json.dump(out,open(os.path.join(HERE,'..','..','notes','hard-primes-data','level2.json'),'w'))
