# For small n, find max e over Type I data 4abd = e n + 1, e | a+b (all a), e searched up to 5 n^2.
from sympy import divisors
for n in [5,13,17,29,37,41,53,61,73,89,97,101,109,113]:
    best=0;cnt=0
    for e in range(1,5*n*n+1):
        if (e*n+1)%4: continue
        N=(e*n+1)//4
        for a in divisors(N):
            for b in divisors(N//a):
                if (a+b)%e==0: cnt+=1; best=max(best,e)
    print(n,cnt,best, best/n)
