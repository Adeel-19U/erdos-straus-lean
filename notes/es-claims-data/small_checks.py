"""Small exact checks for notes/es-claims.md (Brief 136). Run: python3 small_checks.py"""
from sympy import factorint
hard=[int(x) for x in open('hard_lt_1e6.txt')]
sq=[int(x) for x in open('squares.txt')]
out=[]
# Negash 1812.05684 Lemma 1 eq. (2): {6n+1} - {8n+1} = {4n-1} u {(4n-1)^2} u {8n-3} u {(8n-3)^2}
X=10**4
L={6*n+1 for n in range(1,X)}-{8*n+1 for n in range(1,X)}
R={4*n-1 for n in range(1,X)}|{(4*n-1)**2 for n in range(1,X)}|{8*n-3 for n in range(1,X)}|{(8*n-3)**2 for n in range(1,X)}
lim=6*X
out.append(f"Negash Lemma 1(2): elements of the right side < 100 missing from the left side: {sorted(v for v in R if v<100 and v not in L)}")
# Negash Theorem 1 eq. (5): n = 4c1c2 - c1 - c2  <=>  (4c1-1)(4c2-1) = 4n+1 ; fires iff 4n+1 has a divisor 1<r<4n+1 with r = 3 mod 4
def fires5(n):
    N=4*n+1; f=factorint(N)
    return any(q%4==3 for q in f)   # a divisor = 3 mod 4 exists iff some prime factor = 3 mod 4 (then cofactor = 3 mod 4 too)
h5=[p for p in hard if fires5(p)]; s5=[n for n in sq if fires5(n)]
out.append(f"Negash eq.(5) [= chart 4p+1 of Brief 124]: hard primes < 1e6 covered {len(h5)}/{len(hard)}; odd squares s^2 (11<=s<=2999, gcd(s,210)=1) covered {len(s5)}/{len(sq)}")
# Mballa 2502.20935 Theorem 1: exists x0 >= ceil((n+1)/4)+1 with (4x0-n-1) | 2n x0 and (4x0-n+1) | 2n x0
def mballa1(n,XM):
    x0=-(-(n+1)//4)+1
    while x0<=XM:
        a,b=4*x0-n-1,4*x0-n+1
        if a>0 and (2*n*x0)%a==0 and (2*n*x0)%b==0: return x0
        x0+=1
    return 0
hm=[(p,mballa1(p,50*p)) for p in hard[:300]]
sm=[(n,mballa1(n,50*n)) for n in sq[:150]]
out.append(f"Mballa Thm 1, x0 <= 50n: first 300 hard primes covered {sum(1 for _,x in hm if x)}/300; first 150 squares covered {sum(1 for _,x in sm if x)}/150")
out.append("  squares covered (n, x0): "+", ".join(f"({n},{x})" for n,x in sm if x)[:400])
out.append("  hard primes NOT covered (first 10): "+", ".join(str(p) for p,x in hm if not x)[:200])
# Mballa 2602.20036 Prop 4: n = 1 mod 4, b | n, b = 3 mod 4 -> t = n(n+b)/(2b^2), y=z=tb. Never applies to a prime = 1 mod 4.
open('small_checks.txt','w').write('\n'.join(out)+'\n'); print('\n'.join(out))
