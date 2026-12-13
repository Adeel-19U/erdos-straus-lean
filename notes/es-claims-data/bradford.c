/* Bradford arXiv 2602.11774, Lemmas 1-2: for n and m = 4k+3, 1<=l<=2m, gcd(l,m)=1:
   L1 fires iff 4 | mn+1, l | mn+1, (4m-l) | mn+1      (4/n = (4m-l)/(mn+1) + l/(mn+1) + 4/(n(mn+1)))
   L2 fires iff 4 | n+m,  l | n(n+m), (4m-l) | n(n+m)  (4/n = 4/(n+m) + (4m-l)/(n(n+m)) + l/(n(n+m)))
   Prints, per input n, the least m (<= MMAX) at which L1 or L2 fires, or 0 if none.
   With a 2nd argument (strict): L2 uses n+m in place of n(n+m) (same condition for prime n > 4m).
   Usage: bradford MMAX [strict] < list_of_n                                               exact arithmetic */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 g(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){ u64 M=strtoull(v[1],0,10); int strict=c>2; u64 n;
 while(scanf("%llu",&n)==1){ u64 best=0; int kind=0; u64 bl=0;
  for(u64 m=3;m<=M && !best;m+=4){
   u128 N1=(u128)m*n+1, N2=(u128)n+m, P2=strict?N2:(u128)n*N2;
   for(u64 l=1;l<=2*m;l++){ if(g(l,m)!=1) continue;
     if(N1%4==0 && N1%l==0 && N1%(4*m-l)==0){best=m;kind=1;bl=l;break;}
     if(N2%4==0 && P2%l==0 && P2%(4*m-l)==0){best=m;kind=2;bl=l;break;} } }
  printf("%llu %llu %d %llu\n",n,best,kind,bl);} return 0;}
