"""Brief 94: linear sieve (level theta) + switching for e = 3, both kinds.
Target: hard p with no P-prime (q = 2 mod 3) below x^c in N1 N2.  All normalised by M = X V(z), z = x^alpha.
margin(alpha, c) = f(theta/alpha) - 2 * B(alpha, c), B = upper bound for survivors of S(A,z) whose N2 has
its least P-factor in [x^alpha, x^c)  (same bound for N1).
Shape density of N2 = m q1..qk (k even, t1 = least in [alpha,c)), relative to V_{N2}(z):
    2 K alpha^{1/2} mu^{-1/2} prod 1/(2 t_i)   (K = e^{g/2}/sqrt(pi); the 2 is the parity factor, N2 = 1 mod 3)
Switching on n = q_k (largest), loss against truth:
    'selberg': Selberg dim 5/2 on n <= Y, level Y, sifting to omega = min(t_k/2, alpha):
               factor (alpha/omega)^{1/2} * Gamma(7/2) e^{g/2} t_k / omega^2
    'chen':    sieve the bilinear sequence 4bn - 3 (dim 3/2) at level x^{lev} (BV for convolutions),
               sifting to omega = min(lev/2, alpha): factor (alpha/omega)^{1/2} * Gamma(5/2) e^{g/2} / omega
    'perfect': factor 1 (the truth)
"""
import math, sys
import numpy as np
from scipy import integrate
g=0.5772156649015329; EG=math.exp(g); K=math.exp(g/2)/math.sqrt(math.pi)
def f_lin(s):
    if s<=2: return 0.0
    if s<=4: return 2*EG*math.log(s-1)/s
    # 4<s<=6 via f(s) = (1/s)(4 e^g log(s-1)/... ) -- not needed
    raise ValueError(s)
def loss(tk,alpha,mode,lev=0.5):
    if mode=='perfect': return 1.0
    if mode=='selberg':
        om=min(tk/2,alpha); return math.sqrt(alpha/om)*math.gamma(3.5)*math.exp(g/2)*tk/om**2
    if mode=='chen':
        om=min(lev/2,alpha); return math.sqrt(alpha/om)*math.gamma(2.5)*math.exp(g/2)/om
def B2(alpha,c,mode,lev=0.5):
    # t1 in [alpha,c), t2 in [t1, 1-t1], mu = 1-t1-t2 ; substitute mu = v^2
    def inner(t1):
        vmax=math.sqrt(max(0,1-2*t1))
        h=lambda v: 2*(1/(4*t1*(1-v*v-t1)))*loss(1-v*v-t1,alpha,mode,lev)
        return integrate.quad(h,0,vmax,limit=200)[0]
    hi=min(c,0.5)
    if hi<=alpha: return 0.0
    return 2*K*math.sqrt(alpha)*integrate.quad(inner,alpha,hi,limit=200)[0]
def B4(alpha,c,mode,lev=0.5,n=400000,seed=1):
    if 4*alpha>=1: return 0.0
    rng=np.random.default_rng(seed)
    # sample t1..t4 uniform in [alpha,1-3alpha]^4 ordered, mu^{-1/2} singular: sample mu=v^2 instead of t4
    lo,hi=alpha,1-3*alpha
    t=rng.uniform(lo,hi,(n,3)); v=rng.uniform(0,math.sqrt(1-4*alpha),n)
    t.sort(axis=1); t1,t2,t3=t[:,0],t[:,1],t[:,2]; t4=1-v*v-t1-t2-t3
    ok=(t4>=t3)&(t1<c)
    vol=(hi-lo)**3/6*math.sqrt(1-4*alpha)   # ordered 3-simplex-ish volume times v range
    L=np.array([loss(x,alpha,mode,lev) for x in t4[ok]]) if ok.any() else np.array([0.0])
    val=2/(16*t1[ok]*t2[ok]*t3[ok]*t4[ok])*L
    return 2*K*math.sqrt(alpha)*vol*val.sum()/n
def margin(alpha,c,mode,theta=0.5,lev=0.5):
    return f_lin(theta/alpha)-2*(B2(alpha,c,mode,lev)+B4(alpha,c,mode,lev))
def best(c,mode,theta=0.5,lev=0.5):
    best=(-9,None)
    for a in np.linspace(max(0.17,theta/4),min(c,theta/2)-1e-4,60):
        m=margin(a,c,mode,theta,lev)
        if m>best[0]: best=(m,a)
    return best
def cstar(mode,theta=0.5,lev=0.5):
    lo,hi=theta/2-1e-3,0.5
    if best(hi,mode,theta,lev)[0]>0: return hi
    for _ in range(25):
        mid=(lo+hi)/2
        if best(mid,mode,theta,lev)[0]>0: lo=mid
        else: hi=mid
    return lo
if __name__=="__main__":
    # sanity: Brief 89 regime alpha~1/2, theta=1, c=1/2, selberg -> margin with parity factor
    a=0.49945; print("check theta=1 alpha=%.5f c=1/2 selberg margin %.5f (expect ~0.0013)"%(a,margin(a,0.5,'selberg',theta=1.0)))
    for mode in ('selberg','chen','perfect'):
        cs=cstar(mode); m,a=best(cs-1e-3,mode)
        print(f"theta=1/2 {mode:8s}: c* = {cs:.4f}  (best alpha at c*-0.001: {a:.4f}, margin {m:+.4f})")
    print("full statement (c=1/2) at theta=1/2: max margin per mode:")
    for mode in ('selberg','chen','perfect'):
        m,a=best(0.5,mode); print(f"   {mode:8s} {m:+.4f} at alpha {a:.4f}")
