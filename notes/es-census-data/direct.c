/* Independent cross-check: all x<=y<=z with 4/p = 1/x+1/y+1/z by the classical method
   (loop over the least denominator x, then 1/y+1/z = m/n with n = p x, m = 4x - p:
    (my - n)(mz - n) = n^2, so y = (n + delta)/m with delta | n^2, delta == -n mod m, delta <= n).
   Prints 'D p f fI fII' where the type is the number of denominators divisible by p. No parametrisation used. */
#include "common.h"
int main(){ sieve(200000); u64 p;
 while(scanf("%llu",&p)==1){ long f=0,fI=0,fII=0;
  for(u64 x=p/4+1; 4*x<=3*p; x++){ u64 m=4*x-p, n=p*x; u64 q[40];int a[40]; int k=factor(x,q,a); int hasp=0;
   for(int i=0;i<k;i++){ a[i]*=2; if(q[i]==p){a[i]++;a[i]++;hasp=1;} } /* exponents of n^2 = p^2 x^2 */
   if(!hasp){q[k]=p;a[k]=2;k++;}
   /* enumerate divisors of n^2 that are <= n */
   static u64 dv[1<<20]; int nd=1; dv[0]=1;
   for(int i=0;i<k;i++){int n0=nd; u128 pw=1; for(int j=1;j<=a[i];j++){pw*=q[i]; if(pw>n)break; for(int t=0;t<n0;t++){u128 v=(u128)dv[t]*pw; if(v<=n) dv[nd++]=(u64)v;}}}
   u64 r=(m-n%m)%m;
   for(int t=0;t<nd;t++){ u64 de=dv[t]; if(de%m!=r) continue; u64 y=(n+de)/m; if(y<x) continue; u128 z=((u128)n+(u128)n*n/de)/m;
     int cp=(x%p==0)+(y%p==0)+(z%p==0); f++; if(cp==1)fI++; else if(cp==2)fII++; else {fprintf(stderr,"odd type p=%llu\n",p);} } }
  printf("D %llu %ld %ld %ld\n",p,f,fI,fII); fflush(stdout);} }
