/* Brief 91: G_ell = gSet ell, transcribed from optimality/Optimality/GTable.lean (gEnum, gSet).
   usage: gsets LMIN LMAX lit|fast > out
   lit : the Lean definition literally (e over List.range (a+b+1), Type I residue by List.find? over range ell)
   fast: e over the divisors of a+b (smallest-prime-factor table), Type I residue = -e^{-1} mod ell
   Output: one line per prime ell: "ell r1 r2 ..." (sorted, distinct). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
static int isprime(ll n){ if(n<2) return 0; for(ll d=2; d*d<=n; d++) if(n%d==0) return 0; return 1; }
static ll inv_mod(ll e, ll m){ ll g=m, x=0, x1=1, a=e%m; /* ext gcd */ ll b=m; ll s0=1,s1=0; a=e%m; b=m;
  while(b){ ll q=a/b, t=a-q*b; a=b; b=t; t=s0-q*s1; s0=s1; s1=t; } (void)g;(void)x;(void)x1;
  if(a!=1) return -1; s0%=m; if(s0<0) s0+=m; return s0; }
static int *spf; static ll SPFN;
static int ndivs; static ll divs[4096];
static void divisors(ll n){ ll pr[64]; int ex[64], np=0; ll m=n;
  while(m>1){ ll p=spf[m]; int c=0; while(m%p==0){ m/=p; c++; } pr[np]=p; ex[np]=c; np++; }
  ndivs=1; divs[0]=1;
  for(int i=0;i<np;i++){ int cur=ndivs; ll pw=1; for(int c=1;c<=ex[i];c++){ pw*=pr[i]; for(int j=0;j<cur;j++) divs[ndivs++]=divs[j]*pw; } } }
static int cmp(const void*a,const void*b){ ll x=*(ll*)a,y=*(ll*)b; return x<y?-1:x>y; }
int main(int argc, char**argv){
  ll L0=atoll(argv[1]), L1=atoll(argv[2]); int lit=strcmp(argv[3],"lit")==0;
  if(!lit){ SPFN=6*L1+8; spf=malloc(sizeof(int)*(SPFN+1)); for(ll i=0;i<=SPFN;i++) spf[i]=0;
    for(ll i=2;i<=SPFN;i++) if(!spf[i]) for(ll j=i;j<=SPFN;j+=i) if(!spf[j]) spf[j]=i; }
  int ks[4]={1,2,3,6}; ll *res=malloc(sizeof(ll)*100000);
  for(ll l=L0; l<=L1; l++){ if(!isprime(l)) continue;
    int nr=0;
    for(int ki=0;ki<4;ki++){ ll k=ks[ki];
      for(ll a=0;a<k+1;a++){ if(!(0<a && k%a==0)) continue; ll b=k/a*l, s=a+b;
        if(lit){
          for(ll e=0;e<s+1;e++){ if(!(0<e && s%e==0 && e%(4*k)==4*k-1)) continue;
            res[nr++]=(l - e%l)%l;
            ll r1=0; for(ll r=0;r<l;r++) if((r*e+1)%l==0){ r1=r; break; }
            res[nr++]=r1; }
        } else {
          divisors(s);
          for(int i=0;i<ndivs;i++){ ll e=divs[i]; if(e%(4*k)!=4*k-1) continue;
            res[nr++]=(l - e%l)%l;
            ll iv=inv_mod(e,l); res[nr++]= iv<0 ? 0 : (l-iv)%l; }
        } } }
    qsort(res,nr,sizeof(ll),cmp);
    printf("%lld",l); for(int i=0;i<nr;i++) if(i==0||res[i]!=res[i-1]) printf(" %lld",res[i]); printf("\n"); }
  return 0; }
