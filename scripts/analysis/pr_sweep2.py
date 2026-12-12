import sys,itertools
P={31:[23,27],47:[30,35,43],59:[18,23]}
TMAX=int(sys.argv[1]); out=open(sys.argv[2],'w')
def sq(q): return {x*x%q for x in range(1,q)}
for l,ss in P.items():
  for s in ss:
    for extra in [(3,5),(3,7),(5,11),(7,11),(5,13),(7,13),(3,5,7),(5,7,11),(5,7,13),(3,5,7,11)]:
      T=list(extra)+[l]
      for tau in range(1,TMAX):
        if tau%l!=s: continue
        if any((tau%q not in sq(q)) if q!=3 else (tau%3!=1) for q in T if q!=l): continue
        out.write(f"{tau} {','.join(map(str,T))}\n")
