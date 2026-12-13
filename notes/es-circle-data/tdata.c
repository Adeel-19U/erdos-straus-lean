/* Brief 119. For each n on stdin print:
   n  T2all  T2a1  T1all(e<=E1)  T1a1(e<=E1)
   T2: e = -n mod 4, 3 <= e <= (n+4)/3 (complete), N=(n+e)/4, pairs (a,b) with ab | N and e | a+b.
   T1: 4 | e n + 1, e <= E1 = 6n (bounded), N=(en+1)/4, same pairs.
   a1 = pairs with a = 1 (so b = d, d ≡ -1 mod e): Lean's C(T,e,1).  n < 4e5. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
static int *spf; static int SPFN;
static int pf_p[64]; static int pf_k[64]; static int npf;
static u64 divs[200000]; static int ndiv;
static void gen_divs(void){ ndiv=1; divs[0]=1; for(int i=0;i<npf;i++){int cur=ndiv; u64 pw=1; for(int k=1;k<=pf_k[i];k++){pw*=pf_p[i]; for(int j=0;j<cur;j++) divs[ndiv++]=divs[j]*pw;}}}
static long count_pairs(u64 N, u64 e, long *a1){
  gen_divs(); long c=0; int nd=ndiv; u64 *D=malloc(sizeof(u64)*nd); memcpy(D,divs,sizeof(u64)*nd);
  for(int i=0;i<nd;i++){u64 a=D[i]; u64 M=N/a; for(int j=0;j<nd;j++){u64 b=D[j]; if(M%b) continue; if((a+b)%e==0){c++; if(a==1)(*a1)++;}}}
  free(D); return c; }
static void factor_small(u64 N){ npf=0; while(N>1){int p=spf[N]; int k=0; while(N%p==0){N/=p;k++;} pf_p[npf]=p; pf_k[npf]=k; npf++;} }
int main(){
  SPFN=400000; spf=calloc(SPFN+1,sizeof(int));
  for(int i=2;i<=SPFN;i++) if(!spf[i]) for(int j=i;j<=SPFN;j+=i) if(!spf[j]) spf[j]=i;
  /* primes up to 2e6 for the Type I sieve */
  int PL=2000000; char *comp=calloc(PL+1,1); int *pr=malloc(sizeof(int)*200000); int np=0;
  for(int i=2;i<=PL;i++){ if(!comp[i]){pr[np++]=i; for(long j=(long)i*i;j<=PL;j+=i) comp[j]=1;} }
  long n;
  while(scanf("%ld",&n)==1){
    long t2=0,t2a=0,t1=0,t1a=0;
    for(long e=3;e<=(n+4)/3;e++){ if((n+e)%4) continue; u64 N=(n+e)/4; factor_small(N); t2+=count_pairs(N,e,&t2a); }
    long E1=6*n; u64 *rem=malloc(sizeof(u64)*(E1+1)); int (*fp)[16]=malloc(sizeof(int)*16*(E1+1)); unsigned char (*fk)[16]=malloc(16*(E1+1)); unsigned char *nf=calloc(E1+1,1);
    for(long e=1;e<=E1;e++) rem[e]=(u64)e*n+1;
    for(int i=0;i<np;i++){ long p=pr[i]; if((u64)p*p>(u64)E1*n+1) break; if(n%p==0) continue;
      /* e*n ≡ -1 mod p */
      long ninv=1, b=n%p, ex=p-2, m=p; long r=1; long bb=b; while(ex){ if(ex&1) r=(long)((__int128)r*bb%m); bb=(long)((__int128)bb*bb%m); ex>>=1; } ninv=r;
      long r0 = (p - ninv)%p; if(r0==0) r0=p;
      for(long e=r0;e<=E1;e+=p){ int k=0; while(rem[e]%p==0){rem[e]/=p;k++;} if(k){ fp[e][nf[e]]=p; fk[e][nf[e]]=k; nf[e]++; } }
    }
    for(long e=1;e<=E1;e++){ if(((u64)e*n+1)%4) continue; /* build factorization of N=(en+1)/4 */
      npf=0; for(int i=0;i<nf[e];i++){ pf_p[npf]=fp[e][i]; pf_k[npf]=fk[e][i]; if(pf_p[npf]==2){ pf_k[npf]-=2; if(pf_k[npf]==0) continue;} npf++; }
      if(rem[e]>1){ if(rem[e]>2147483647ULL){ /* large prime cofactor: handle as single prime via direct pair loop */ }
        pf_p[npf]=0; pf_k[npf]=1; }
      /* gen divisors with possibly big prime */
      u64 big = rem[e]>1? rem[e]:0; int nn=npf; ndiv=1; divs[0]=1;
      for(int i=0;i<nn;i++){int cur=ndiv; u64 pw=1; for(int k=1;k<=pf_k[i];k++){pw*=pf_p[i]; for(int j=0;j<cur;j++) divs[ndiv++]=divs[j]*pw;}}
      if(big){int cur=ndiv; for(int j=0;j<cur;j++) divs[ndiv++]=divs[j]*big;}
      u64 N=((u64)e*n+1)/4; int nd=ndiv; u64 *D=malloc(sizeof(u64)*nd); memcpy(D,divs,sizeof(u64)*nd);
      for(int i=0;i<nd;i++){u64 a=D[i]; u64 M=N/a; for(int j=0;j<nd;j++){u64 bq=D[j]; if(M%bq) continue; if((a+bq)%e==0){t1++; if(a==1)t1a++;}}}
      free(D);
    }
    free(rem); free(fp); free(fk); free(nf);
    printf("%ld\t%ld\t%ld\t%ld\t%ld\n",n,t2,t2a,t1,t1a); fflush(stdout);
  }
}
