# cross-check xi_adpell.py against xi_levels (type ad, alpha = j-1) for integer targets at p = 17
import subprocess, re, sys
sys.path.insert(0,'.')
import xi_adpell as A
p=17; D1=S=40; I=8
for tau in [3,6,10,11,12,14,20,22,23,24,27,28,29,31,37,39,40,41,5,7]:
    xl=set()
    for j in range(1,7):
        r=subprocess.run(['/tmp/xl','ad',str(p),str(j),str(tau)],capture_output=True,text=True,env={'AL':str(j-1),'FAST':'1'})
        for l in r.stdout.splitlines():
            if not l.startswith('HIT'): continue
            d=dict(re.findall(r'(\w+)=(\d+)',l)); x,y,d1=int(d['x']),int(d['y']),int(d['d1'])
            P=p**j; X,Y=(x,y) if (x+tau*y)%P==0 else (y,x); s=(X+tau*Y)//P
            if d1<=D1 and s<=S: xl.add((j,d1,s,X,Y))
    hits=[]; st={'sol':0}
    for d1 in range(1,D1+1):
        if d1%p: 
            for s in range(1,S+1): A.search(p,tau,d1,s,I,hits,st)
    mine=set((h[0],h[1],h[2],h[4],h[5]) for h in hits if h[0]<=6)
    print(tau, len(xl), len(mine), 'OK' if xl==mine else 'DIFF', sorted(xl)[:3], sorted(mine-xl)[:3], sorted(xl-mine)[:3], flush=True)
