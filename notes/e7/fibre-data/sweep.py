# Brief 97: apply the fibre test p*minU(N/p) > sigma(N/p) (p prime, p || N) to the capacity-test survivors <= X.
# Threshold test minU(M) > sigma(M)/p via ./fibre (if some prime q || M with M/q <= 512) or ./brute (M <= 2048). Computed, guide only.
import sys, subprocess, re
X=int(sys.argv[1]); LIM=float(sys.argv[2]) if len(sys.argv)>2 else 60
def fac(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def sigma(n):
    s=1
    for p,e in fac(n).items(): s*=(p**(e+1)-1)//(p-1)
    return s
out=subprocess.run(['python3','../literature-data/cap.py',str(X)],capture_output=True,text=True).stdout
surv=eval(re.search(r'first survivors: (\[.*\])',out).group(1))
assert int(re.search(r'not excluded by capacity: (\d+)',out).group(1))==len(surv), 'raise the 30 in cap.py'
memo={}
def test(M,T):
    """True if minU(M) >= T+1 (computed), False if some choice leaves <= T, None if undecided."""
    if (M,T) in memo: return memo[M,T]
    f=fac(M); qs=[q for q,e in f.items() if e==1 and M//q<=512]
    try:
        if qs:
            q=max(qs); r=subprocess.run(['./fibre',str(M),str(q),str(T)],capture_output=True,text=True,timeout=LIM).stdout
        elif M<=2048:
            r=subprocess.run(['./brute',str(M),'prune',str(T)],capture_output=True,text=True,timeout=LIM).stdout
        else: memo[M,T]=None; return None
        v=('>=' in r)
    except Exception: v=None
    memo[M,T]=v; return v
done=[];left=[]
for N in surv:
    ok=None; why=[]
    for p,e in sorted(fac(N).items(),reverse=True):
        if e!=1: continue
        M=N//p; T=sigma(M)//p
        r=test(M,T); why.append((p,{True:'pass',False:'FAILS',None:'undecided'}[r]))
        if r: ok=(p,M,T+1,sigma(M)); break
    (done if ok else left).append((N,ok if ok else why))
for N,ok in done: print(N,"excluded: p=%d M=%d minU(M)>=%d, p*%d=%d > sigma(M)=%d"%(ok[0],ok[1],ok[2],ok[2],ok[0]*ok[2],ok[3]))
print("candidates:",len(surv),"excluded:",len(done))
for N,why in left: print(N,fac(N),"not excluded:",why if why else "no prime p || N")
