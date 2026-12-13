/* nog_brute.c -- Brief 75 check: all G hits of p by trying every prime l <= 13p+6 (direct definition). Usage: nog_brute Lmax < primes  -> p hits distinct_l least_l */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef long long ll;
static ll inv(ll a, ll m){ ll g=m,x=0,x1=1,aa=a%m; while(aa){ ll q=g/aa,t=g-q*aa; g=aa; aa=t; t=x-q*x1; x=x1; x1=t;} return g==1?((x%m)+m)%m:-1; }
int main(int argc,char**argv){ u64 Lm=strtoull(argv[1],0,10); unsigned char*c=calloc(Lm+1,1);
  for(u64 i=2;i*i<=Lm;i++) if(!c[i]) for(u64 j=i*i;j<=Lm;j+=i) c[j]=1;
  static const int K[4]={1,2,3,6}; u64 p;
  while(scanf("%llu",&p)==1){ long h=0,d=0; u64 lmin=0; u64 L1=13*p+6; if(L1>Lm){fprintf(stderr,"too big\n");return 1;}
    for(u64 l=5;l<=L1;l++){ if(c[l]) continue; int any=0;
      u64 rII=(l-p%l)%l; ll ip=inv(p%l,l); if(ip<0) continue; u64 rI=(l-(u64)ip)%l;
      for(int ki=0;ki<4;ki++){ int k=K[ki]; for(int a=1;a<=k;a++){ if(k%a) continue; u64 s=a+(u64)(k/a)*l;
        for(int t=0;t<2;t++){ u64 r=t?rI:rII; for(u64 e=r;e<=s;e+=l){ if(!e) continue; if(s%e==0&&e%(4*k)==(u64)(4*k-1)){h++;any=1;} } } } }
      if(any){d++; if(!lmin)lmin=l;} }
    printf("%llu\t%ld\t%ld\t%llu\n",p,h,d,lmin); }
  return 0; }
