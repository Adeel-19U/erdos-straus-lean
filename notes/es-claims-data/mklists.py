# hard = Mordell's six classes mod 840; squares: s odd, gcd(s,210)=1
import sys
from sympy import isprime
EXC={1,121,169,289,361,529}
hp=[p for p in range(2,10**6) if p%840 in EXC and isprime(p)]
open('hard_lt_1e6.txt','w').write('\n'.join(map(str,hp))+'\n')
from math import gcd
sq=[s*s for s in range(11,3001,2) if gcd(s,210)==1]
assert all(x%840 in EXC for x in sq)
open('squares.txt','w').write('\n'.join(map(str,sq))+'\n')
print(len(hp),len(sq))
