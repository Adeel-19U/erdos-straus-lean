/* Brief 119: all Type II a=1 solutions (k,e,m) of n = 4kem - 4k - e for n up to ~4e9, same two charts as
   Brief 114's full.c (k<=e: divisors of n+4k; e<k: divisors of n+e), but factoring the window [n, n+W]
   with a small segmented sieve instead of a full spf table.  Input: one n per line.
   Output: n total big(0.2) big(0.25) big(0.3)  (min(k,e) >= n^theta). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
#define MAXW 200000
static u64 rem_[MAXW]; static u64 fp[MAXW][12]; static unsigned char fa[MAXW][12], nf[MAXW];
static u64 *pr; static int npr;
static void window(u64 n, u64 W){
  for(u64 i=0;i<W;i++){ rem_[i]=n+i; nf[i]=0; }
  for(int t=0;t<npr;t++){ u64 q=pr[t]; if(q*q>n+W) break; u64 s=(n%q)?q-n%q:0;
    for(u64 i=s;i<W;i+=q){ int c=0; while(rem_[i]%q==0){rem_[i]/=q;c++;} fp[i][nf[i]]=q; fa[i][nf[i]]=c; nf[i]++; } }
  for(u64 i=0;i<W;i++) if(rem_[i]>1){ fp[i][nf[i]]=rem_[i]; fa[i][nf[i]]=1; nf[i]++; } }
static int divs(u64 i, u64 *d){ int nd=1; d[0]=1; for(int j=0;j<nf[i];j++){ int cur=nd; u64 pw=1;
    for(int c=1;c<=fa[i][j];c++){ pw*=fp[i][j]; for(int l=0;l<cur;l++) d[nd++]=d[l]*pw; } } return nd; }
int main(){
  int L=70000; char *c=calloc(L,1); pr=malloc(sizeof(u64)*L); for(int i=2;i<L;i++) if(!c[i]){ pr[npr++]=i; for(int j=2*i;j<L;j+=i) c[j]=1; }
  static u64 d[1<<15]; u64 n;
  while(scanf("%lu",&n)==1){
    u64 K=(u64)sqrt((double)n/3)+4, E=(u64)sqrt((double)n/2)+4; u64 W=4*K+8; if(E+8>W) W=E+8; if(W>MAXW){fprintf(stderr,"W\n");return 1;}
    window(n,W); double th[3]={pow(n,0.2),pow(n,0.25),pow(n,0.3)}; long tot=0,big[3]={0,0,0};
    for(u64 k=1; 3*k*k <= n+4*k+3; k++){ int nd=divs(4*k,d);
      for(int i=0;i<nd;i++){ u64 e=d[i]; if(e<k) continue; if((n+e)%(4*k)) continue; if((n+4*k+e)%(4*k*e)) continue;
        tot++; for(int t=0;t<3;t++) if(k>=th[t]&&e>=th[t]) big[t]++; } }
    for(u64 e=3; 2*e*e <= n+8; e+=4){ if((n+e)%4) continue; int nd=divs(e,d);
      for(int i=0;i<nd;i++){ u64 u=d[i]; if(u%4) continue; u64 k=u/4; if(k<=e) continue; if((n+4*k)%e) continue; if((n+4*k+e)%(4*k*e)) continue;
        tot++; for(int t=0;t<3;t++) if(k>=th[t]&&e>=th[t]) big[t]++; } }
    printf("%lu %ld %ld %ld %ld\n",n,tot,big[0],big[1],big[2]); fflush(stdout); }
}
