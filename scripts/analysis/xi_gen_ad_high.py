# usage: python3 xi_gen_ad_high.py j al     (prints up to 12 level-j type-ad centres with that al)
# Type-ad data with small x, d1, built without factoring: D runs over the class -Q mod 4 d1 x (D < 10^6) and
# must divide 4 d1 x^2 + Q; then y = (Q + D)/(4 d1 x) and a1 = (x + y)/D.  Each datum is checked as f h = 4a^2 d + 1.
# Needs j - al odd (Lemma 2.3 of notes/xi5-all-levels.md: otherwise there is no datum at all).
import random, sys
p=17; j=int(sys.argv[1]); al=int(sys.argv[2]); P=p**j; Q=p**(al+j); out={}
for x in range(1,300):
    if x%p==0: continue
    for d1 in range(1,100):
        if d1%p==0: continue
        m=4*d1*x; N=4*d1*x*x+Q
        for D in range((-Q)%m or m, 10**6, m):
            if N%D: continue
            y=(Q+D)//m
            if y<x or (x+y)%D: continue
            a1=(x+y)//D
            if a1%p==0: continue
            mp=4*a1*d1; f=mp*x-1; h=mp*y-1
            assert f*h==4*(p**al*a1)**2*(p**(j-al)*d1)+1
            for c in ((-f)%P,(-h)%P):
                if c%p: out[c]=(x,y,d1,D)
T=list(out); random.seed(1); random.shuffle(T); print(' '.join(map(str,T[:12])))
