from math import log
N=10**6
phi=list(range(N+1))
for i in range(2,N+1):
    if phi[i]==i:
        for j in range(i,N+1,i): phi[j]-=phi[j]//i
s=0.0; marks={}
targets={1:None,2:None,3:None,5:None,10:None,20:None}
for e in range(3,N+1,4):
    s+=1/phi[e]
    A=1+2*s
    for t in targets:
        if targets[t] is None and A>=t-1e-9 and t>1: targets[t]=e
    if e in (3,7,11,15,19,23,31,47,63,99,143,199,999,9999,99999,999999-2):
        print(e, round(s,4), round(s/log(e),4), "kappa=1+2s=",round(1+2*s,3))
print("least E with 1+2*sigma>=A:",targets)
