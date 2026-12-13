import sys
from math import isqrt
def cnt(n):
    c=0
    for k in range(1,n):
        u=4*k
        if u-1>n+u: break
        for m in range(1,(n+u)//(u-1)+2):
            q=u*m-1
            if q>n+u: break
            if (n+u)%q==0 and (n+u)//q>=1: c+=1
    return c
for n in map(int,sys.argv[1:]): print(n,cnt(n))
