import random, math
from sympy import isprime
M={1,121,169,289,361,529}
lo,hi=10**5,160000
sq=[s*s for s in range(3,int(math.isqrt(hi))+1,2) if math.gcd(s,210)==1]
hard=[p for p in range(lo,hi) if p%840 in M and isprime(p)]
random.seed(119)
ctrl=random.sample([p for p in range(lo,hi) if p%24==1 and p%840 not in M and isprime(p)],len(hard))
open('sq.in','w').write('\n'.join(map(str,sq))+'\n')
open('hard.in','w').write('\n'.join(map(str,hard))+'\n')
open('ctrl.in','w').write('\n'.join(map(str,ctrl))+'\n')
print(len(sq),len(hard),len(ctrl))
