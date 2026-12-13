/* Brief 114: ALL Type II a=1 solutions (k,e,m) of n = 4kem - 4k - e, via the two charts
   k <= e : e | n+4k  (factor n+4k, k <= sqrt((n+4k)/3)+1)
   e <  k : 4k | n+e  (factor n+e,  e <= sqrt(n/2)+2)
   Then check 4ke | n+4k+e.  Output per n as boxes.c.  argv[1]=max n (for the spf table), argv[2]=full flag. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#define B 32
static uint32_t *spf; static uint64_t LIM;
static const double TH[6]={0.1,0.2,0.25,0.3,0.35,0.4};
static long box[B][B], tot, big[6]; static double th[6];
static int lg(uint64_t x){int r=0; while(x>1){x>>=1;r++;} return r;}
static void rec(uint64_t k,uint64_t e){ box[lg(k)][lg(e)]++; tot++; for(int t=0;t<6;t++) if(k>=th[t]&&e>=th[t]) big[t]++; }
static int divisors(uint64_t x, uint64_t *d){ /* x < LIM */
  uint64_t p[32]; int a[32], w=0; while(x>1){ uint64_t q=spf[x]; int c=0; while(x%q==0){x/=q;c++;} p[w]=q;a[w]=c;w++; }
  int nd=1; d[0]=1; for(int i=0;i<w;i++){ int cur=nd; uint64_t pw=1; for(int c=1;c<=a[i];c++){ pw*=p[i]; for(int j=0;j<cur;j++) d[nd++]=d[j]*pw; } } return nd; }
int main(int argc,char**argv){
  LIM = strtoull(argv[1],0,10) + 4*(uint64_t)sqrt((double)strtoull(argv[1],0,10)) + 100; int full=atoi(argv[2]);
  spf = calloc(LIM, 4);
  for(uint64_t i=2;i<LIM;i++) if(!spf[i]){ for(uint64_t j=i;j<LIM;j+=i) if(!spf[j]) spf[j]=i; }
  static uint64_t d[1<<16]; uint64_t n;
  while(scanf("%lu",&n)==1){
    for(int i=0;i<B;i++)for(int j=0;j<B;j++)box[i][j]=0; tot=0; for(int t=0;t<6;t++){big[t]=0; th[t]=pow((double)n,TH[t]);}
    for(uint64_t k=1; 3*k*k <= n+4*k+3; k++){ uint64_t X=n+4*k; int nd=divisors(X,d);
      for(int i=0;i<nd;i++){ uint64_t e=d[i]; if(e<k) continue; if((n+e)%(4*k)) continue; if((n+4*k+e)%(4*k*e)) continue; rec(k,e);} }
    for(uint64_t e=3; 2*e*e <= n+8; e+=4){ if((n+e)%4) continue; uint64_t X=n+e; int nd=divisors(X,d);
      for(int i=0;i<nd;i++){ uint64_t u=d[i]; if(u%4) continue; uint64_t k=u/4; if(k<=e) continue; if((n+4*k)%e) continue; if((n+4*k+e)%(4*k*e)) continue; rec(k,e);} }
    printf("%lu %ld",n,tot); for(int t=0;t<6;t++) printf(" %ld",big[t]);
    if(full){ printf(" |"); for(int i=0;i<B;i++)for(int j=0;j<B;j++) if(box[i][j]) printf(" %d,%d:%ld",i,j,box[i][j]); }
    printf("\n"); fflush(stdout);
  }
}
