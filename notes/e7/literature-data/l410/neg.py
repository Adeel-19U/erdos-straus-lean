# Brief 101: sets W of distinct moduli, coprime to 10, with Z_W(1) < 0 (exact).
#  clique:  W = {d | n2 : 3 | d}             Z = 1 - s_3 * prod_{q != 3} (1 + s_q)
#  full:    W = {d | n2 : d > 1}              Z = sum_k u_k e_k(s),  u_k = sum over set partitions of a k-set of (-1)^#blocks
from fractions import Fraction as F
from sympy import primerange
import math
def s(p,a): return sum(F(1,p**e) for e in range(1,a+1))
def u(K):   # u_k via Stirling numbers of the second kind
    S=[[0]*(K+1) for _ in range(K+1)]; S[0][0]=1
    for n in range(1,K+1):
        for k in range(1,n+1): S[n][k]=k*S[n-1][k]+S[n-1][k-1]
    return [sum((-1)**k*S[n][k] for k in range(n+1)) for n in range(K+1)]
def zfull(ss):
    e=[F(1)]+[F(0)]*len(ss)
    for x in ss:
        for k in range(len(e)-1,0,-1): e[k]+=e[k-1]*x
    uu=u(len(ss)); return sum(uu[k]*e[k] for k in range(len(e)))
def zclique(s3,rest): return 1-s3*math.prod([1+x for x in rest])
if __name__=='__main__':
    for a,b,X in [(4,1,61),(6,2,61),(6,2,67),(8,2,67),(8,3,61),(10,3,59),(6,2,71),(5,1,79),(4,1,97),(3,1,89)]:
        Q=[q for q in primerange(7,X+1)]
        s3=s(3,a); rest=[s(q,b) for q in Q]
        zc=zclique(s3,rest); zf=zfull([s3]+rest)
        print(f"3^{a} * prod_{{7<=q<={X}}} q^{b}: #primes {len(Q)+1}, Zclique={float(zc):.5f}, Zfull={float(zf):.5f}")
