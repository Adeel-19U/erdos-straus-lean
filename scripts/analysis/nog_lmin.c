/* nog_lmin.c -- Brief 75: least prime l in (L0, L1] with p mod l in G_l, for many p (one sieve). [computed]
 * Same direct test as gshare_one.c (Brief 71). Usage: nog_lmin L0 L1 < primes  -> p  l(p) or 0 */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef long long ll;
static ll inv(ll a, ll m){ ll g=m,x=0,x1=1,aa=a%m; while(aa){ ll q=g/aa,t=g-q*aa; g=aa; aa=t; t=x-q*x1; x=x1; x1=t;} return g==1?((x%m)+m)%m:-1; }
int main(int argc,char**argv){ u64 L0=strtoull(argv[1],0,10), L1=strtoull(argv[2],0,10);
  unsigned char*c=calloc(L1+1,1); for(u64 i=2;i*i<=L1;i++) if(!c[i]) for(u64 j=i*i;j<=L1;j+=i) c[j]=1;
  u64*pl=malloc(sizeof(u64)*(L1/2+10)); long n=0; for(u64 l=(L0+1>5?L0+1:5);l<=L1;l++) if(!c[l]) pl[n++]=l;
  static const int K[4]={1,2,3,6}; u64 p;
  while(scanf("%llu",&p)==1){ u64 found=0;
    for(long i=0;i<n&&!found;i++){ u64 l=pl[i]; u64 rII=(l-p%l)%l; ll ip=inv(p%l,l); if(ip<0) continue; u64 rI=(l-(u64)ip)%l;
      for(int ki=0;ki<4&&!found;ki++){ int k=K[ki]; for(int a=1;a<=k&&!found;a++){ if(k%a) continue; u64 s=a+(u64)(k/a)*l;
        for(int t=0;t<2&&!found;t++){ u64 r=t?rI:rII; for(u64 e=r;e<=s;e+=l){ if(!e) continue; if(s%e==0&&e%(4*k)==(u64)(4*k-1)){found=l;break;} } } } } }
    printf("%llu\t%llu\n",p,found); fflush(stdout); }
  return 0; }
