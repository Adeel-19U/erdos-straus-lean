# pr_sweep59.py -- candidate points eta(tau;T) in U(59,s), s in P_59 = {18,23}, with wider T than pr_sweep2.py.  [computed]
# T = {2, 59} + 0..3 primes (tau = 9, 17, 25 mod 32: a 2-adic unit = 1 mod 8 but not 1 mod 32), or {59} + 1..3 primes if TWO=0
# T = {59} + 1..3 primes from EXTRA (primes > 59 are unconstrained in U(59,s); primes 5..53 need tau a non-zero
# square there; 3 needs tau = 1 mod 3). usage: pr_sweep59.py TMAX maxextra out [TWO]
import sys, itertools
L=59; S=[18,23]
EXTRA=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,61,67,71,73]
TMAX=int(sys.argv[1]); MX=int(sys.argv[2]); out=open(sys.argv[3],'w'); TWO=int(sys.argv[4]) if len(sys.argv)>4 else 0
sq={q:{x*x%q for x in range(1,q)} for q in EXTRA}
def ok(t,q):
  if t%q==0: return False
  if q==3: return t%3==1
  if q<L: return t%q in sq[q]
  return True
n=0
for r in range(0 if TWO else 1,MX+1):
  for ex in itertools.combinations(EXTRA,r):
    T=sorted(ex+(L,)+((2,) if TWO else ()))
    for s in S:
      for t in range(s,TMAX,L):
        if TWO and t%32 not in (9,17,25): continue
        if all(ok(t,q) for q in ex):
          out.write(f"{t} {','.join(map(str,T))}\n"); n+=1
print(n)
