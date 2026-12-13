# Brief 101 cross-check: Hough-Nielsen Thm 2 (Simpson-Zeilberger) chain condition for D(n):
# order primes by s_p decreasing; rho_k = Z_full(s_1..s_k); need rho_1 >= rho_2 >= ... >= rho_r > 0.
import sys, numpy as np
from fractions import Fraction as F
from neg import zfull, s
from shearer_odd import fac
LIM=int(sys.argv[1]); sig=np.zeros(LIM+1,dtype=np.int64)
for d in range(1,LIM+1,2): sig[d::2*d]+=d
bad=[];cnt=0
for n in range(3,LIM+1,2):
    if sig[n]<2*n: continue
    cnt+=1; ss=sorted((s(p,a) for p,a in fac(n).items()),reverse=True)
    rho=[zfull(ss[:k]) for k in range(1,len(ss)+1)]
    if not (all(rho[i]>=rho[i+1] for i in range(len(rho)-1)) and rho[-1]>0): bad.append(n)
print("odd non-deficient n <=",LIM,":",cnt,"chain-condition failures:",len(bad),bad[:10])
