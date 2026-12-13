import numpy as np
from math import exp, pi, sqrt, log, gamma
from scipy import integrate
EG=0.5772156649015329
K=exp(EG/2)/sqrt(pi)
def psis(alpha,kmax=12,n=4000):
    # psi_k(y) on grid y in [0,1]; psi_0 = y^-1/2 (singular) handled analytically in psi_1
    ys=np.linspace(0,1,n+1)
    def psi1(y):
        if y<=alpha: return 0.0
        # int_alpha^y (y-t)^-1/2 /(2t) dt ; substitute u=sqrt(y-t)
        f=lambda u: 1.0/(y-u*u)  # (2u du)/(u) /(2t) = du/t
        return integrate.quad(f,0,sqrt(y-alpha))[0]
    out=[None, np.array([psi1(y) for y in ys])]
    h=ys[1]
    for k in range(2,kmax+1):
        prev=out[-1]; cur=np.zeros_like(ys)
        for i,y in enumerate(ys):
            if y<=k*alpha: continue
            ts=ys[(ys>=alpha)&(ys<=y)]
            if len(ts)<2: continue
            vals=np.interp(y-ts,ys,prev)/(2*ts)
            cur[i]=np.trapezoid(vals,ts)
        out.append(cur)
    res={0:1.0}
    for k in range(1,kmax+1): res[k]=out[k][-1]/gamma(k+1)
    return res
if __name__=="__main__":
    for a in [0.05,0.1,0.2,0.25,0.3,0.5]:
        r=psis(a,kmax=min(12,int(1/a)+1),n=2000)
        tot=sum(r.values())*K*sqrt(a)
        ev=sum(v for k,v in r.items() if k%2==0)*2*K*sqrt(a)
        print(a,"all-k (->1 as a->0):",round(tot,4)," G_even:",round(ev,4)," G0:",round(2*K*sqrt(a),4))
