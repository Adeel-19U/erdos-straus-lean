import numpy as np, sys
N=10**8
s=np.ones(N+1,dtype=bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]
EXC={1,121,169,289,361,529}
r=P%840
hard=P[np.isin(r,list(EXC))]
ctrl=P[(P%24==1)&~np.isin(r,list(EXC))]
rng=np.random.default_rng(114)
ctrl=np.sort(rng.choice(ctrl,size=len(hard),replace=False))
np.savetxt('hard.in',hard,fmt='%d'); np.savetxt('ctrl.in',ctrl,fmt='%d')
sq=np.array([s*s for s in range(11,10001,2) if s%3 and s%5 and s%7],dtype=np.int64)
np.savetxt('sq.in',sq,fmt='%d')
print(len(hard),len(ctrl),len(sq))
