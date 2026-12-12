# All witness classes (Type II: e|a+b, n=-e mod 4ab; Type I: e|a+b, ne=-1 mod 4ab) that contain a
# point xi_l(tau) = (tau at l, 1 at every other prime), for an integer tau >= 1, in reduced form
# (a1, Z b1, e), Z = l^j.  Exhaustive by the bounds of notes/hard-primes.md §2:
#   e = 4 a1 b1 k - 1,  c1 e = a1 + Z b1,  II: a1 + tau c1 = mu Z,  I: tau a1 + c1 = mu Z,
#   4 mu k a1 b1 c1 = Ba a1 + Bc c1  (II: Ba=b1+mu, Bc=tau b1+mu; I: swapped)
#   m = min(a1,c1) <= (tau+1)/(4 mu k) + 1/2,  mu k <= (tau+1)/2,
#   other variable y = m(lx b1 + mu)/(G b1 - mu), G = 4 mu k m - ly >= 1, b1 <= mu(1 + m(G + lx))/G.
def solutions(tau):
    out=set()
    for form in ('II','I'):
        for mu in range(1, tau+2):
            for k in range(1, (tau+1)//(2*mu)+1):
                if 2*mu*k > tau+1: break
                mmax=int((tau+1)/(4*mu*k)+0.5)+1
                for m in range(1, mmax+1):
                    for case in ('a','c'):   # which of a1, c1 equals m
                        for b1 in range(1, 10**7):
                            Ba,Bc=(b1+mu, tau*b1+mu) if form=='II' else (tau*b1+mu, b1+mu)
                            if case=='a': lx,ly=(Ba//b1 if False else None),None
                            # y*(4 mu k m b1 - Coef_y) = m*Coef_x
                            if case=='a': cx,cy=Ba,Bc   # a1=m fixed: c1*(4mukm b1 - Bc) = m Ba
                            else: cx,cy=Bc,Ba           # c1=m fixed: a1*(4mukm b1 - Ba) = m Bc
                            den=4*mu*k*m*b1-cy
                            # stopping bound: G = 4 mu k m - (coef of b1 in cy) ; b1 <= mu(1+m(G+lam_x))/G
                            lam_y=(cy-mu)//b1; lam_x=(cx-mu)//b1
                            G=4*mu*k*m-lam_y
                            if G<1: break
                            if b1> mu*(1+m*(G+lam_x))//G + 1: break
                            if den<=0 or (m*cx)%den: continue
                            y=m*cx//den
                            if y<m: continue
                            a1,c1=(m,y) if case=='a' else (y,m)
                            num=a1+tau*c1 if form=='II' else tau*a1+c1
                            if num%mu: continue
                            Z=num//mu; e=4*a1*b1*k-1
                            assert c1*e==a1+Z*b1
                            out.add((form,Z,a1,b1,c1,e,mu,k))
    return out
def lpow(Z,l):
    if Z<l: return 0
    j=0
    while Z%l==0: Z//=l; j+=1
    return j if Z==1 else 0
def check(form,tau,l,a,b,e):
    """direct: does class contain xi_l(tau)? modulus 4ab; at l need l-part | tau+e (II) or tau e+1 (I); elsewhere 1+e."""
    m=4*a*b; lp=1
    while m%l==0: m//=l; lp*=l
    if (a+b)%e: return False
    if form=='II': return (1+e)%m==0 and (tau+e)%lp==0
    return (1+e)%m==0 and (tau*e+1)%lp==0
if __name__=="__main__":
    import sys, json
    T=int(sys.argv[1]) if len(sys.argv)>1 else 60
    allsol={}
    for tau in range(1,T+1):
        S=solutions(tau)
        allsol[tau]=sorted(S)
        Zs=sorted({s[1] for s in S})
        print(tau,len(S),Zs[:40],flush=True)
    json.dump({t:[list(s) for s in v] for t,v in allsol.items()},open('xi_ab.json','w'))
