# check the type-B and type-ad identities of notes/xi5-pell.md on xi_levels hits
import sys, re
p=17
def parse(l):
    d=dict(re.findall(r'(\w+)=([\d.e+]+)',l)); return d
nB=nad=0; bad=0
for l in open(sys.argv[1]):
    if not l.startswith('HIT'): continue
    d=parse(l); j=int(d['j']); P=p**j; u=int(d['tau']); ty=l.split('type=')[1].split()[0]
    if ty in ('B','I3B'):
        a=int(d['a']); dd=int(d['d']); g=round(float(d['g'])); N=4*a*a*dd+1
        assert N%g==0 and (g*P+1)%(4*a*dd)==0
        w=(g*P+1)//(4*a*dd); r=(a+w)//g; assert (a+w)%g==0
        C = u if ty=='B' else u*u%P
        A,W=(a,w) if (-4*a*a*dd-C)%P==0 else (w,a)
        assert (-4*A*A*dd-C)%P==0
        # clean form: P | A + C W, P | 4 A d W - 1, (4AdW-1)/P | A+W
        assert (A+C*W)%P==0 and (4*A*dd*W-1)%P==0 and (A+W)%((4*A*dd*W-1)//P)==0
        s=(A+C*W)//P
        # factorisation: h h' = P^2 + 4 d r^2, h = h' = -P mod 4dr, h + C h' = 0 mod P
        h=4*dd*r*A-P; hp=4*dd*r*W-P
        assert h*hp==P*P+4*dd*r*r and h>0 and hp>0 and (h+P)%(4*dd*r)==0 and (hp+P)%(4*dd*r)==0 and (h+C*hp)%P==0
        # conic in (h,P): h^2 - sigma h P + C P^2 = -4 C d r^2,  sigma = 4drs - C - 1, and h + C h' = sigma P
        sig=4*dd*r*s-C-1
        assert h*h-sig*h*P+C*P*P==-4*C*dd*r*r and h+C*hp==sig*P
        # (B3) conic in (A,W) for fixed (d,r,s): A^2 - (4drs - C - 1) A W + C W^2 = -r s
        assert A*A-sig*A*W+C*W*W==-r*s
        nB+=1
    else:
        al=int(d['al']); x=int(d['x']); y=int(d['y']); D=int(d['D']); a1=int(d['a1']); d1=int(d['d1'])
        dl=j-al; Q=p**(al+j); a=p**al*a1; dd=p**dl*d1; m=4*a1*d1
        f=m*x-1; h=m*y-1
        assert f*h==4*a*a*dd+1 and 4*d1*x*y==Q+D and x+y==a1*D
        # centre -f = -x/y, or -h; orient so that X + u Y = 0 mod P
        X,Y=(x,y) if (-f-u)%P==0 else (y,x)
        assert (X+u*Y)%P==0
        s=(X+u*Y)//P
        # (AD): s(4 a1 d1 X Y - X - Y) = 17^al a1 (X + u Y)
        assert s*(4*a1*d1*X*Y-X-Y)==p**al*a1*(X+u*Y)
        if dl==1: assert a1*(X+u*Y)**2==p*s*s*(4*a1*d1*X*Y-X-Y)
        nad+=1
print("B/I3B checked:",nB," ad checked:",nad)
