/* Brief 119: points of n = x*y*z - x - y with z ≡ 3 (mod 4), x <= y, for n on stdin (n < 2^62).
   Equivalently z*n + 1 = (z*x - 1)(z*y - 1).  Split: "I" = 4 divides zx-1 or zy-1 (Lean's C(I,z,1), a = 1 Type I);
   "S" = both factors ≡ 2 (mod 4).  Chart: fix x (x <= sqrt(n/3)+2), divisors D of n + x with D ≡ -1 (mod x), D = x z - 1, y = (n+x)/D >= x. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64;
int main(){ int PL=200000; char*c=calloc(PL+1,1); int*pr=malloc(sizeof(int)*20000); int np=0;
 for(int i=2;i<=PL;i++) if(!c[i]){pr[np++]=i; for(long j=(long)i*i;j<=PL;j+=i)c[j]=1;}
 u64 n; while(scanf("%llu",&n)==1){ long M=(long)sqrt((double)n/3)+3; u64 *rem=malloc(8*(M+1)); int (*fp)[16]=malloc(64*(M+1)); unsigned char (*fk)[16]=malloc(16*(M+1)); unsigned char*nf=calloc(M+1,1);
  for(long x=1;x<=M;x++) rem[x]=n+x;
  for(int i=0;i<np;i++){ u64 p=pr[i]; if(p*p>n+M) break; long r0=(long)((p - n%p)%p); if(r0==0) r0=p; for(long x=r0;x<=M;x+=p){int k=0; while(rem[x]%p==0){rem[x]/=p;k++;} fp[x][nf[x]]=p; fk[x][nf[x]]=k; nf[x]++;}}
  long cI=0,cS=0,cO=0;
  for(long x=1;x<=M;x++){ u64 m=n+x; static u64 D[100000]; int nd=1; D[0]=1;
   for(int i=0;i<nf[x];i++){int cur=nd; u64 pw=1; for(int k=1;k<=fk[x][i];k++){pw*=fp[x][i]; for(int j=0;j<cur;j++) D[nd++]=D[j]*pw;}}
   if(rem[x]>1){int cur=nd; for(int j=0;j<cur;j++) D[nd++]=D[j]*rem[x];}
   for(int j=0;j<nd;j++){ u64 d=D[j]; if((d+1)%x) continue; u64 z=(d+1)/x; if(z%4!=3) continue; u64 y=m/d; if(y<(u64)x) continue;
     u64 f1=z*x-1, f2=z*y-1; if(f1%4==0||f2%4==0) cI++; else if(f1%4==2&&f2%4==2) cS++; else cO++; } }
  printf("%llu\t%ld\t%ld\t%ld\n",n,cI,cS,cO); fflush(stdout); free(rem);free(fp);free(fk);free(nf);} }
