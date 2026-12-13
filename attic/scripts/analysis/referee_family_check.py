# Brief 16 (referee): computed check that every Fam.Mem class (optimality/Xi5/Families.lean on
# delegate/xi5-lean), parameters 1..12, gives an N-point of Elsholtz-Tao Sigma^I_n / Sigma^II_n by
# their Section 10 formulas for large n, hence a solution. Run: python3 -I referee_family_check.py
# Check: for every Fam.Mem class (as defined in Xi5/Families.lean), the Section 10 tuple
# (a,b,c,d,e,f) is a positive-integer point of Sigma^I_n / Sigma^II_n and gives a solution.
from math import gcd
from fractions import Fraction as F
import itertools, random
def mem(fam,p,n):
    a,b,c=p
    if fam=='I1': A,D,f=p; return (n+f)%(4*A*D)==0 and (4*A*A*D+1)%f==0
    if fam=='I2': A,C,f=p; return (n+f)%(4*A*C)==0 and (A*n+C)%f==0 and gcd(f,4*A*C)==1
    if fam=='I3': C,D,f=p; return (n+f)%(4*C*D)==0 and (n*n+4*C*C*D)%f==0 and gcd(f,4*C*D)==1
    if fam=='I4': A,B,e=p; return (e*n+1)%(4*A*B)==0 and (A+B)%e==0 and gcd(e,4*A*B)==1
    if fam=='II1': A,B,e=p; return (n+e)%(4*A*B)==0 and (A+B)%e==0 and gcd(e,4*A*B)==1
    if fam=='II2': A,D,f=p; return (f+1)%(4*A*D)==0 and (n+4*A*A*D)%f==0
    if fam=='II3': A,D,e=p; return (n+4*A*A*D+e)%(4*A*D*e)==0 and gcd(4*A*D,e)==1
def tup(fam,p,n):
    n=F(n)
    if fam=='I1': a,d,f=p; e=F(4*a*a*d+1,f); c=(n+f)/(4*a*d); return (a,c*e-a,c,d,e,f)
    if fam=='I2': a,c,f=p; return (a,(n*a+c)/f,c,(n+f)/(4*a*c),(n*a+a*f+c)/(f*c),f)
    if fam=='I3': c,d,f=p; return ((n+f)/(4*c*d),(n*n+4*c*c*d+n*f)/(4*c*d*f),c,d,((n+f)**2+4*c*c*d)/(4*c*c*d*f),f)
    if fam=='I4': a,b,e=p; s=(n*e+1)/(4*a*b); return (a,b,F(a+b,e),s,e,4*a*F(a+b,e)*s-n)
    if fam=='II1': a,b,e=p; return (a,b,F(a+b,e),(n+e)/(4*a*b),e,F(a+b,e)*(n+e)/b-1)
    if fam=='II2': a,d,f=p; c=F(f+1,4*a*d); return (a,c*(n+4*a*a*d)/f-a,c,d,(n+4*a*a*d)/f,f)
    if fam=='II3': a,d,e=p; return (a,(n+e)/(4*a*d),(n+4*a*a*d+e)/(4*a*d*e),d,e,(n+4*a*a*d)/e)
def check(fam,t,n):
    a,b,c,d,e,f=t
    if any(v.denominator!=1 or v<=0 for v in map(F,t)): return 'notpos'
    if fam.startswith('II'):
        eqs=[4*a*b*d==n+e,c*e==a+b,4*a*b*c*d==a+b+n*c,4*a*c*d==f+1,e*f==n+4*a*a*d,b*f==n*c+a]
        x,y,z=a*b*d,a*c*d*n,b*c*d*n
    else:
        eqs=[4*a*b*d==n*e+1,c*e==a+b,4*a*b*c*d==n*a+n*b+c,4*a*c*d==n+f,e*f==4*a*a*d+1,b*f==n*a+c]
        x,y,z=a*b*d*n,a*c*d,b*c*d
    if not all(eqs): return 'eqfail'
    if 4*x*y*z!=n*(y*z+x*z+x*y): return 'esfail'
    return 'ok'
random.seed(1); stats={}
for fam in ['I1','I2','I3','I4','II1','II2','II3']:
  for p in itertools.product(range(1,13),repeat=3):
    mods={'I1':4*p[0]*p[1],'I2':4*p[0]*p[1]*p[2],'I3':4*p[0]*p[1]*p[2],'I4':4*p[0]*p[1],'II1':4*p[0]*p[1],'II2':p[2],'II3':4*p[0]*p[1]*p[2]}
    m=mods[fam]
    big=10**6*m
    for r in range(m):
      if not mem(fam,p,r): continue
      for n in (big+r, 2*big+r+ m):
        assert mem(fam,p,n)
        res=check(fam,tup(fam,p,n),n)
        stats[(fam,res)]=stats.get((fam,res),0)+1
      if gcd(r,m)!=1: stats[(fam,'nonprim')]=stats.get((fam,'nonprim'),0)+1
for k in sorted(stats): print(k,stats[k])
