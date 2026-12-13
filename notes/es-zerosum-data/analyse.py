import sys, collections, math
# cols: p e kind jac Om om tau box Hs hit zc bc nres
def load(f):
    D=collections.defaultdict(list)
    for l in open(f):
        r=list(map(int,l.split())); D[r[0]].append(r)
    return D
def isprime(n): return n>1 and all(n%i for i in range(2,int(n**.5)+1))
mode=sys.argv[1]
D=load(sys.argv[2])
if mode=='validate':
    ex={}
    for l in open('../per-prime-data/extremes.tsv').read().split('\n')[1:]:
        if l: r=l.split('\t'); ex[int(r[0])]=(int(r[4]),int(r[5]))
    bad=0; n=0
    for p,rows in D.items():
        e2=min([r[1] for r in rows if r[2]==2 and r[9]]+[999]); e1=min([r[1] for r in rows if r[2]==1 and r[9]]+[999])
        n+=1
        if (e2,e1)!=ex[p]: bad+=1; 
        if bad and bad<5 and (e2,e1)!=ex[p]: print('mismatch',p,(e2,e1),ex[p])
    print('validated',n,'mismatches',bad)
if mode=='stats':
    rows=[r for v in D.values() for r in v]
    # Type II, prime e>3, admissible
    print('== Type II, prime e, admissible (jac=-1)')
    print('e  pairs  hit%  Zcert%  Bcert%  meanOmega  meanomega  meanbox  %box>=phi  Zthr(K=1): 2*Om>=e-2 %   |H|=e-1 %')
    tot=collections.Counter()
    for e in range(7,200,4):
        if not isprime(e): continue
        R=[r for r in rows if r[1]==e and r[2]==2 and r[3]==-1]
        if not R: continue
        n=len(R); h=sum(r[9] for r in R); z=sum(r[10]==1 for r in R); b=sum(r[11]==1 for r in R)
        mo=sum(r[4] for r in R)/n; mw=sum(r[5] for r in R)/n; mb=sum(r[7] for r in R)/n
        bx=sum(r[7]>=e-1 for r in R); k1=sum(2*r[4]>=e-2 for r in R); full=sum(r[8]==e-1 for r in R)
        tot['n']+=n; tot['h']+=h; tot['z']+=z; tot['b']+=b
        if e<=43 or e in (67,83,103,127,163,199) or e%40==3:
            print(f"{e:3d} {n:6d} {100*h/n:5.1f} {100*z/n:6.2f} {('%6.2f'%(100*b/n)) if R[0][11]>=0 else '   -  '} {mo:6.2f} {mw:6.2f} {mb:8.1f} {100*bx/n:6.1f} {100*k1/n:8.2f} {100*full/n:6.1f}")
    print('all prime admissible e<200: pairs',tot['n'],'hit%',round(100*tot['h']/tot['n'],2),'Z%',round(100*tot['z']/tot['n'],3),'B%',round(100*tot['b']/tot['n'],3))
    # conditional: hit rate given Z fails
    R=[r for r in rows if r[2]==2 and r[3]==-1 and r[10]>=0]
    nz=[r for r in R if r[10]==0]; print('Type II admissible prime e: hit rate when Z fails', round(100*sum(r[9] for r in nz)/len(nz),2), 'of',len(nz))
    # per prime: least e with hit vs least e with certificate
    print('== per prime (both kinds, all e<200)')
    e1s=[];ezs=[];ebs=[];none=0;nb=0
    for p,v in D.items():
        e1=min([r[1] for r in v if r[9]]+[999]); ez=min([r[1] for r in v if r[10]==1]+[999]); eb=min([r[1] for r in v if r[11]==1]+[999])
        ezb=min(ez,eb)
        e1s.append(e1); ezs.append(ez); ebs.append(ezb)
        if ez==999: none+=1
        if ezb==999: nb+=1
    n=len(e1s); print('primes',n,'max least-hit e',max(e1s),'| certified by Z at some e<200:',n-none,f'({100*(n-none)/n:.2f}%)','| by Z or B:',n-nb,f'({100*(n-nb)/n:.2f}%)')
    q=sorted(e1s); print('least-hit e quartiles',q[n//4],q[n//2],q[3*n//4],q[-1])
    qz=sorted(x for x in ebs if x<999); 
    if qz: print('least certified e (Z or B) quartiles among certified',qz[len(qz)//4],qz[len(qz)//2],qz[3*len(qz)//4])
    # same-e: at the least hit e, was it certified?
    same=sum(1 for p,v in D.items() for r in v if r[9] and r[1]==min(x[1] for x in v if x[9]) and (r[10]==1 or r[11]==1))
    print('witness at least e certified (rows):',same)
