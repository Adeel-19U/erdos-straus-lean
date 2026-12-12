# Brief 22: two checks of the W computation (the (★) enumeration of hp_xi_ab.py).   [computed]
#  1. brute force on a box (tau <= 40, mu < 8, k < 6, a1, b1 < 80): every solution of (★) is in solutions(tau);
#  2. for every prime 11 <= l <= 61 and non-residue s: hp_point (exhaustive over ab <= 2e5, independent code)
#     finds a witness class containing xi_l(s) iff (★) does, with the same least ab.
# usage: python3 hp_selfcheck.py      (needs ./hp_point; ~15 s)
from hp_sets import *
bad=n=0
for tau in range(1,41):
    keys={(f,a1,b1,c1,mu,k) for (f,Z,a1,b1,c1,e,mu,k) in solutions(tau)}
    for form in ('II','I'):
        for mu in range(1,8):
            for k in range(1,6):
                for b1 in range(1,80):
                    Ba,Bc=(b1+mu,tau*b1+mu) if form=='II' else (tau*b1+mu,b1+mu)
                    for a1 in range(1,80):
                        den=4*mu*k*a1*b1-Bc
                        if den<=0 or (Ba*a1)%den: continue
                        c1=Ba*a1//den
                        if ((a1+tau*c1) if form=='II' else (tau*a1+c1))%mu: continue
                        n+=1; bad+=(form,a1,b1,c1,mu,k) not in keys
print(f"box: {n} solutions of (★), {bad} missing from the enumeration")
pts=[];keys=[]
for l in primes_upto(61):
    if l<11: continue
    for s in range(1,l):
        if not qr(s,l): pts.append((s,[l])); keys.append((l,s))
v=xpoint(pts,200000); mism=0
for (l,s),b in zip(keys,v):
    hits=[x for x in solutions(s) if lpow(x[1],l)]
    mn=min((x[2]*x[1]*x[3] for x in hits),default=0)
    if (b>0)!=bool(hits) or (hits and b!=mn): mism+=1; print("MISMATCH",l,s,b,mn)
print(f"points xi_l(s): {len(keys)} checked, {mism} mismatches between (★) and hp_point")
