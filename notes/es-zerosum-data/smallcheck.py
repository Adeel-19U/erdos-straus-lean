# Exhaustive/random check of the exact threshold for safe primes e (m=(e-1)/2 prime):
# every multiset of m elements of (Z/e)^x \ {1} containing a non-residue has -1 in its +-product set,
# and m copies-minus-one of a generator do not.
import itertools, random
def pm(e,S):
    A={1}
    for g in S:
        gi=pow(g,-1,e); A=A|{x*g%e for x in A}|{x*gi%e for x in A}
    return A
def nonres(e,g): return pow(g,(e-1)//2,e)==e-1
for e in (7,11,23,47):
    m=(e-1)//2; el=list(range(2,e))
    if e<=11:
        it=itertools.combinations_with_replacement(el,m); mode='exhaustive'
    else:
        random.seed(e); it=(tuple(random.choice(el) for _ in range(m)) for _ in range(200000)); mode='random 2e5'
    bad=0;n=0
    for S in it:
        if not any(nonres(e,g) for g in S): continue
        n+=1
        if e-1 not in pm(e,S): bad+=1
    gen=next(g for g in el if all(pow(g,(e-1)//q,e)!=1 for q in (2,m)))
    print(e,mode,'tested',n,'failures',bad,'| generator x (m-1) hits -1:', e-1 in pm(e,[gen]*(m-1)))
# composite m: arbitrarily long failing sequences, e=43 (m=21), K = subgroup of order 7
e=43; K=[x for x in range(1,e) if pow(x,7,e)==1]; k=next(x for x in K if x!=1)
n=next(g for g in range(2,e) if nonres(e,g) and (e-g)%e not in K)
print('e=43: n=%d then 500 copies of k=%d (order 7): -1 hit?'%(n,k), e-1 in pm(e,[n]+[k]*500))
