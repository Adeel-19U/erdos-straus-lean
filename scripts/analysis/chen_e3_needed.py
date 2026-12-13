import math, numpy as np
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chen_e3 import *
print("alpha  f(1/2a)   2B_perfect(c=1/2)  model 1-G0^2=1-2.268a   loss needed (x truth)")
rows=[]
for a in (0.17,0.18,0.19,0.2,0.21,0.22,0.23,0.24,0.245):
    bp=2*(B2(a,0.5,'perfect')+B4(a,0.5,'perfect'))
    f=f_lin(0.5/a); rows.append((f/bp,a))
    print(f"{a:.3f}  {f:.4f}   {bp:.4f}            {1-4*K*K*a:.4f}                 {f/bp:.3f}")
print("max loss needed:",max(rows))
# losses of the real switchings relative to truth at typical configs
for tk in (0.3,0.4,0.5,0.6,0.7):
    print(f"t_k={tk}: selberg loss {loss(tk,0.2,'selberg'):.1f}   chen loss {loss(tk,0.2,'chen'):.2f}")
# c just above 1/4: what factor nu on Chen's loss is needed?
def ok(nu,c):
    for a in np.linspace(0.2,0.2499,80):
        m=f_lin(0.5/a)-2*nu*(B2(a,c,'chen')+B4(a,c,'chen'))
        if m>0: return True
    return False
for c in (0.26,0.3,0.35,0.5):
    lo,hi=0.0,1.0
    for _ in range(20):
        mid=(lo+hi)/2
        if ok(mid,c): lo=mid
        else: hi=mid
    print(f"c={c}: Chen-type loss must be cut by factor {lo:.3f} (i.e. loss <= {lo*loss(0.5,0.2,'chen'):.2f} x truth)")
