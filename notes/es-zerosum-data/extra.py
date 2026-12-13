import sys, collections
D=collections.defaultdict(list)
for l in open(sys.argv[1]):
    r=list(map(int,l.split())); D[r[0]].append(r)
rows=[r for v in D.values() for r in v]
print('max e with a Z certificate:', max([r[1] for r in rows if r[10]==1]+[0]), '| with a B certificate:', max([r[1] for r in rows if r[11]==1]+[0]))
print('Z certificates by e:', sorted(collections.Counter(r[1] for r in rows if r[10]==1).items()))
print('B certificates by e:', sorted(collections.Counter(r[1] for r in rows if r[11]==1).items()))
B=collections.defaultdict(lambda:[0,0,0])
for p,v in D.items():
    e1=min(r[1] for r in v if r[9]); cert=min([r[1] for r in v if r[10]==1 or r[11]==1]+[999])
    k='3' if e1<=3 else '7' if e1<=7 else '11-19' if e1<=19 else '23-39' if e1<=39 else '>=43'
    B[k][0]+=1; B[k][1]+= cert<999; B[k][2]+= cert<=e1
print('least-hit e bucket: primes, certified at some e<200, certified at an e <= least-hit e')
for k in ['3','7','11-19','23-39','>=43']:
    if k in B: print(' ',k,B[k])
# random-set heuristic: P(-1 in R) ~ min(1,|R|/|H|) where |R|<=box; compare with actual by e (Type II admissible prime e)
print('heuristic check (Type II, admissible prime e): e, actual hit%, mean min(1,box/(2|H|))%')
for e in (11,19,23,31,43,67,83,103,127,163,199):
    R=[r for r in rows if r[1]==e and r[2]==2 and r[3]==-1]
    if R: print(' ',e, round(100*sum(r[9] for r in R)/len(R),1), round(100*sum(min(1,r[7]/(2*r[8])) for r in R)/len(R),1))
