# Brief 119 inputs in [9e8, 1e9): every hard prime (Mordell's six classes mod 840) -> hard9all.in;
# 40,000 random control primes (≡ 1 mod 24, outside the classes; seed 119) -> ctrl9.in;
# every square s^2 there with gcd(s, 210) = 1 -> sq9.in.
import numpy as np
A,B=900_000_000,1_000_000_000
s=np.ones(B-A,dtype=bool)
L=int(B**.5)+1; small=np.ones(L,dtype=bool); small[:2]=False
for i in range(2,int(L**.5)+1):
    if small[i]: small[i*i::i]=False
for q in np.nonzero(small)[0]:
    s[(-A)%q::q]=False
P=np.nonzero(s)[0].astype(np.int64)+A
EXC=[1,121,169,289,361,529]; r=P%840
hard=P[np.isin(r,EXC)]; ctrl=P[(P%24==1)&~np.isin(r,EXC)]
np.savetxt('hard9all.in',hard,fmt='%d')
rng=np.random.default_rng(119)
np.savetxt('ctrl9.in',np.sort(rng.choice(ctrl,40000,replace=False)),fmt='%d')
sq=[t*t for t in range(30001,31623,2) if t%3 and t%5 and t%7 and A<=t*t<B]
np.savetxt('sq9.in',np.array(sq,dtype=np.int64),fmt='%d')
print(len(hard),len(ctrl),len(sq))
