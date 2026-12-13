"""Brief 114: check the cubic forms of C(II,e,1), C(I,e,1) against the Lean definitions (brute force).
Type II a=1:  n = x*y*z - x - y  with x = 4k, y = e, z = m        (4 | x)
Type I  a=1:  n = x*y*z - x - y  with x = m, y = j, z = e         (4 | y*z - 1)
Equivalently pairs (x,y) with x | n+y, y | n+x, z = (n+x+y)/(x*y)."""
import sys
from math import gcd, isqrt
def divs(N):
    out=[]
    for d in range(1,isqrt(N)+1):
        if N%d==0: out += [d] if d*d==N else [d,N//d]
    return out
def condII1(e,n):  # Lean CondII e 1 n
    return (n+e)%4==0 and any((1+d)%e==0 for d in divs((n+e)//4))
def condI1(e,n):
    return (e*n+1)%4==0 and any((1+d)%e==0 for d in divs((e*n+1)//4))
def cubicII(n):  # set of e with a solution n = 4k*e*m - 4k - e
    S=set(); E=(n+4)//3+1
    for k in range(1,(n+3)//8+2):
        u=4*k
        # e = (n+4k)/(4km-1)
        for m in range(1,(n+u)//(u-1)+2):
            q=u*m-1
            if (n+u)%q==0: S.add((n+u)//q)
    return S
def cubicI(n):   # n = m*j*e - m - j, 4 | j*e-1 ; e = (n+m+j)/(m*j)
    S=set()
    for m in range(1,n+2):
        for j in range(1,(n+m)//max(m-1,1)+2):
            if m*j>n+m+j: break
            if (n+m+j)%(m*j)==0:
                e=(n+m+j)//(m*j)
                if (j*e-1)%4==0: S.add(e)
    return S
bad=0; tested=0
ns=[n for n in range(5,1500) if n%4==1]
for n in ns:
    E=max(n//2,50)
    a={e for e in range(1,n+10) if condII1(e,n)}
    b={e for e in cubicII(n)}
    c={e for e in range(1,n+10) if condI1(e,n)}
    d=cubicI(n)
    tested+=1
    if a!=b or c!=d:
        bad+=1; print("MISMATCH",n,sorted(a^b)[:5],sorted(c^d)[:5])
print("n = 1 mod 4 in [5,1500):",tested,"checked, mismatches:",bad)
# squares in Mordell classes: no a=1 condition of either kind at any e
sq=[s*s for s in range(11,400) if gcd(s,210)==1]
z=[n for n in sq if cubicII(n) or any(condI1(e,n) for e in range(1,4*n,4) if e%4==3)]
print("odd squares s^2, gcd(s,210)=1, s<400:",len(sq),"with an a=1 solution (II or I):",len(z))
