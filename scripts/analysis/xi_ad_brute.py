import sys
from xi_ad_gen import gen  # brute-force cross-check of xi_ad_gen (notes/xi5-ad.md §5.2)
tau=int(sys.argv[1]); RM=int(sys.argv[2]); D1=12; S=4
b=set()
for R in range(1,RM+1):
    for s in range(1,S+1):
        T=17*s*R
        for y in range(1,T//tau+1):
            x=T-tau*y
            if x<1: break
            n=4*x*y; d1=(17*R*R)//n+1; D=n*d1-17*R*R
            if d1>D1 or d1%17==0 or D<1 or D>x+y or (x+y)%D: continue
            a1=(x+y)//D
            if a1%17==0: continue
            m=4*a1*d1; P=17*R
            if (m*x-1+tau)%P or (tau*(m*y-1)+1)%P: continue
            b.add((d1,s,R,x,y))
g=set((t[0],t[1],t[2],t[3],t[4]) for t in gen(tau,D1,S,RM))
print(len(b),len(g),sorted(b-g)[:5],sorted(g-b)[:5])
