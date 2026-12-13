/* Kill test for candidate C1 (Burgess seeding). For each hard prime p: q0 = least prime non-residue mod p.
   e_seed = least e = 3 mod 4 (e <= EMAX) such that for kind II (N=(p+e)/4) or kind I (N=(ep+1)/4), q0 | N and
   some divisor d of N with q0 | d has d = -1 mod e.   Also e1 = least e with any d|N, d=-1 mod e (a = 1 condition).
   Output: p q0 e1 e_seed kind  (e_seed = -1 if none <= EMAX). */
#include "common.h"
#include "rho.h"
static int has_div(u64*q,int*a,int k,u64 e,u64 need){ /* need: prime that must divide d (0 = none) */
 static u64 res[1<<16]; static char hasq[1<<16]; int n=1; res[0]=1%e; hasq[0]=0;
 for(int i=0;i<k;i++){int n0=n;u64 qq=q[i]%e,pw=1;for(int j=1;j<=a[i];j++){pw=mulmod(pw,qq,e);for(int t=0;t<n0;t++){res[n]=mulmod(res[t],pw,e);hasq[n]=hasq[t]||(q[i]==need);n++;}}}
 for(int t=0;t<n;t++) if(res[t]==e-1 && (need==0||hasq[t])) return 1; return 0;}
int main(int argc,char**argv){ u64 EMAX=strtoull(argv[1],0,10); sieve(1000); u64 p; u64 q[64]; int a[64];
 while(scanf("%llu",&p)==1){ u64 q0=0; for(int i=0;i<NPR;i++){ if(legendre(p,PR[i])==-1 && legendre(PR[i]%p? PR[i]:0,p)==-1){q0=PR[i];break;} }
   if(!q0){ printf("%llu\t0\t-\t-\n",p); continue;}
   long e1=-1,es=-1; int kind=-1;
   for(u64 e=3;e<=EMAX && es<0;e+=4){
     for(int t=0;t<2;t++){ u64 N= t==0? (p+e)/4 : (e*p+1)/4; int need_seed = (es<0) && (N%q0==0);
       if(e1>=0 && !need_seed) continue;
       int k=factor2(N,q,a);
       if(e1<0 && has_div(q,a,k,e,0)) e1=e;
       if(need_seed && has_div(q,a,k,e,q0)){ es=e; kind=t; }
     } }
   printf("%llu\t%llu\t%ld\t%ld\t%s\n",p,q0,e1,es,kind==0?"II":kind==1?"I":"-"); fflush(stdout);} }
