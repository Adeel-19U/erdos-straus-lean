# For each (l,s) in P, T in candidate sets, list integers tau < TMAX giving a point eta(tau;T) in U(l,s):
# tau = s mod l, tau a nonzero square mod each q in T\{l}, gcd(tau, prod T)=1.
import json,sys,subprocess
P={23:[7,10,17,19],31:[23,27],47:[11,15,22,30,35,39,41,43],53:[34,39],59:[18,23]}
TMAX=int(sys.argv[1]); out=open(sys.argv[2],'w')
def sq(q): return {x*x%q for x in range(1,q)}
for l,ss in P.items():
  for s in ss:
    for T in ([5,l],[7,l],[5,7,l]):
      for tau in range(1,TMAX):
        if tau%l!=s: continue
        if any(tau%q not in sq(q) for q in T if q!=l): continue
        out.write(f"{tau} {','.join(map(str,T))}\n")
