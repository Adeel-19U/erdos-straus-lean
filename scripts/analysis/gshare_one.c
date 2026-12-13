/* gshare_one.c -- Brief 71: for one p, the least prime l in (L0, L1] with p mod l in G_l. [computed]
 * Direct test, no G table: p mod l in G_l iff some k in {1,2,3,6}, a | k, b = (k/a) l, and e with
 * e | a+b, e = -1 mod 4k, and l | p+e (Type II row) or l | p*e+1 (Type I row).
 * Only e = r, r+l, r+2l, ... <= a+b are tried (r = -p mod l, resp. -1/p mod l), which is exact.
 * Build: gcc -O3 -march=native -o gshare_one gshare_one.c   Usage: gshare_one p L0 L1 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64; typedef long long ll;
static ll inv(ll a, ll m){ ll g=m,x=0,x1=1,aa=a%m; while(aa){ ll q=g/aa,t=g-q*aa; g=aa; aa=t; t=x-q*x1; x=x1; x1=t;} return g==1?((x%m)+m)%m:-1; }
int main(int argc,char**argv){ u64 p=strtoull(argv[1],0,10), L0=strtoull(argv[2],0,10), L1=strtoull(argv[3],0,10);
  unsigned char*c=calloc(L1/2+1,1); /* odd sieve */
  for(u64 i=3;i*i<=L1;i+=2) if(!c[i/2]) for(u64 j=i*i;j<=L1;j+=2*i) c[j/2]=1;
  static const int K[4]={1,2,3,6};
  for(u64 l=(L0+1)|1; l<=L1; l+=2){ if(c[l/2]||l<5) continue;
    u64 rII=(l-p%l)%l; ll ip=inv(p%l,l); if(ip<0) continue; u64 rI=(l-(u64)ip)%l;
    for(int ki=0;ki<4;ki++){ int k=K[ki]; for(int a=1;a<=k;a++){ if(k%a) continue; u64 s=a+(u64)(k/a)*l;
      for(int t=0;t<2;t++){ u64 r= t?rI:rII; for(u64 e=r; e<=s; e+=l){ if(!e) continue; if(s%e==0 && e%(4*k)==(u64)(4*k-1)){
        printf("%llu\t%llu\t%s\tk=%d a=%d e=%llu\n",p,l,t?"I":"II",k,a,e); return 0; } } } } }
  }
  printf("%llu\tnone in (%llu, %llu]\n",p,L0,L1); return 0; }
