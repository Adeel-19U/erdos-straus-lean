#!/usr/bin/env python3
"""Python prototype of the three Lean cores of optimality/Xi5 (brief 8). A guide, not a proof.

usage: proto.py J [u ...]     checks levels 0..J for the targets u (default 5 7); prints failures
(solutions of a core, i.e. centres) and the B pairs that need the deep check, with its result.
"""
def inv(a,P): return pow(a,-1,P) if P>1 else 0
def run(j, us=(5,7)):
    P=17**j
    fails=[]; cnt={'ab':0,'B':0,'ad':0}; passes=[]
    # AB core targets: tau with P | e + tau ; II1: tau=u, I4: tau = u^-1
    abT=sorted({u%P for u in us}|{inv(u,P)%P for u in us}) if P>1 else [0]
    a=1
    while 4*a<=3*P:
        t=1
        while 4*a*t<=3*P:
            cnt['ab']+=1
            N=4*a*a*t+P
            for tau in abT:
                tp=inv(tau,P) if P>1 else 0
                r0=(P-(tp*4*a*a*t)%P)%P
                bound=N//(P-tau)
                for i in range(bound//P+1):
                    A=r0+i*P
                    if A>=1 and N%A==0 and (A+P)%(4*a*t)==0 and (N//A+tau)%P==0:
                        fails.append(('ab',j,tau,a,t,A))
            t+=1
        a+=1
    # B core: tau in {u, u^2}
    bT=sorted({u%P for u in us}|{(u*u)%P for u in us})
    m=1
    while 4*m<=2*P+1:
        d=1
        while 4*d*m<=2*P+1:
            cnt['B']+=1
            for tau in bT:
                if (tau+4*m*m*d)%P==0: passes.append(('Ba',j,tau,m,d))
                if (4*tau*d*m*m+1)%P==0: passes.append(('Bw',j,tau,m,d))
            d+=1
        m+=1
    # AD core: tau=u
    for u in us:
        tau=u%P; tp=inv(tau,P) if P>1 else 0
        x=1
        while 4*x*x-2*x<=P*P:
            Ymax=(x+P*P)//(4*x-1)
            for y0 in ((P-(x*tp)%P)%P, (P-(tau*x)%P)%P):
                for i in range(Ymax//P+1):
                    y=y0+i*P
                    if y<x or y<1: continue
                    for k in range(j,2*j+1):
                        cnt['ad']+=1
                        M=4*x*y; r=(M-(17**k)%M)%M
                        if r!=0 and (x+y)%r==0: fails.append(('ad',j,tau,x,y,k,r))
            x+=1
    return cnt,fails,passes
def deep(j,kind,tau,m,d):
    P=17**j; out=[]
    if kind=='Ba':
        a=m; N=4*a*a*d+1; k=1
        while 4*a*d*k-P<=N:
            D=4*a*d*k-P
            if D>=1 and N%D==0:
                g=N//D; w=g*k-a
                out.append((k,g,w,w>=a,g%17==0))
            k+=1
    else:
        w=m; N=4*d*w*w+1; k=1
        while 4*d*w*k-P<=N:
            D=4*d*w*k-P
            if D>=1 and N%D==0:
                g=N//D; a=g*k-w
                out.append((k,g,a,a>=w,(tau+4*a*a*d)%P==0,g%17==0))
            k+=1
    return out

if __name__ == "__main__":
    import sys
    J = int(sys.argv[1]); us = tuple(int(x) for x in sys.argv[2:]) or (5, 7)
    for j in range(J + 1):
        c, f, p = run(j, us)
        d = [(q, deep(j, q[0], *q[2:])) for q in p]
        print(j, c, "failures", f[:10], "deep hits", [x for x in d if x[1]], flush=True)
