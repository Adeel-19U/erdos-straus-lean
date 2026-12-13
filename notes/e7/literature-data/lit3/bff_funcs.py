from fractions import Fraction as F
def f_test(fa):
    x=[F(p**s-1,(p-2)*p**s+1) for p,s in fa]
    pr=F(1)
    for xi in x: pr*=1+xi
    return pr-sum(x)
def g_test(fa):
    (p1,s1)=fa[0]
    w=F(p1**s1-1,(p1-2)*p1**s1+1); z1=F(p1**(s1-1)-1,(p1-2)*p1**s1+1)
    z=[z1]+[F(p**s-1,(p-3)*p**s+2) for p,s in fa[1:]]
    pr=1+w
    for zi in z[1:]: pr*=1+zi
    z2,z3,z4,z5=z[1:5]
    return pr-w-(1+w-z1)*sum(z[1:])-z1*z2*z3*z4*z5*(1/z2+2/z3+3/z4+3/z5)
