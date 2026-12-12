# Brief 22 (hard primes): the sets G_l, W_l, S_l and helpers.   Search guide; see notes/hard-primes.md.
#   G_l: residues s mod l covered by ONE witness with ab = k*l, k in {1,2,3,6}   [paper, §2]
#   W_l: non-residues s such that the point xi_l(s) (s at l, 1 at every other prime) lies in no
#        witness class at all  [paper (★) + computed, exhaustive within proved bounds, §3]
#   S_l: residues mod l of the hard core H_l of Brief 6 (notes/hard-cores.json on research-notes)
import os, json, subprocess
from hp_cover import qr, divisors, primes_upto
from hp_xi_ab import solutions, lpow
HERE=os.path.dirname(os.path.abspath(__file__))
HC=os.environ.get('HARD_CORES', os.path.join(HERE,'..','..','notes','hard-cores.json'))
_H=None
def S(l):
    global _H
    if _H is None: _H=json.load(open(HC))
    return sorted({r%l for r in _H[str(l)]['core']})
_SOL={}
def W(l):
    out=[]
    for s in range(1,l):
        if qr(s,l): continue
        if s not in _SOL: _SOL[s]=solutions(s)
        if not any(lpow(x[1],l) for x in _SOL[s]): out.append(s)
    return out
def G(l):
    """{s: (ab, a, b, e, kind)}: ab = k l, k in {1,2,3,6}, e | a+b, e = -1 (mod 4k); s = -e (kind 2) or -1/e (kind 1) mod l"""
    g={}
    for k in (1,2,3,6):
        for a in divisors(k):
            b=(k//a)*l
            for e in divisors(a+b):
                if (e+1)%(4*k) or e%l==0: continue
                for kind,t in ((2,(-e)%l),(1,(-pow(e,-1,l))%l)):
                    if t not in g or g[t][0]>k*l: g[t]=(k*l,a,b,e,kind)
    return g
XPOINT=os.environ.get('HP_POINT', os.path.join(HERE,'hp_point'))
def xpoint(pts,B):
    """least ab <= B of a witness class containing the point (r at every prime of Q, 1 elsewhere); 0 if none"""
    inp="\n".join(f"{r} {','.join(map(str,Q))}" for r,Q in pts)+"\n"
    o=subprocess.run([XPOINT,str(B),'-'],input=inp,capture_output=True,text=True).stdout.strip().split("\n")
    return [int(x.split("\t")[2]) for x in o]
def rand_point(l,s,rng):
    """random integer r = 1 mod 8, a QR mod every odd prime < l, r = s mod l, plus random higher digits;
    used as the point (r at every prime <= l, 1 at every prime > l): a point of U(l,s)"""
    Q=primes_upto(l); N=1; r=0
    for q in Q:
        m=8 if q==2 else q
        if q==2: x=1
        elif q==l: x=s
        else:
            while True:
                x=rng.randrange(1,q)
                if qr(x,q): break
        t=((x-r)*pow(N,-1,m))%m if N>1 else x
        r+=N*t; N*=m
    return r+N*rng.randrange(0,10**6), Q
