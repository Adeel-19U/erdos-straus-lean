// Brief 73 check: hard primes p<=X; failure of C(T,e,1) for all e in S (both kinds),
// (a) full condition (some divisor d of N_T with d = -1 mod e), (b) prime-factor-only condition.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint32_t *spf; static uint64_t LIM;
static int fac(uint64_t n, uint64_t *P, int *K){int k=0; while(n>1){uint64_t q=spf[n];int c=0;while(n%q==0){n/=q;c++;}P[k]=q;K[k]=c;k++;}return k;}
static int fullok(uint64_t n,int e){ // some divisor = -1 mod e
  uint64_t P[20];int K[20];int k=fac(n,P,K); static char have[1000],nh[1000]; for(int i=0;i<e;i++)have[i]=0; have[1%e]=1;
  for(int i=0;i<k;i++){ for(int r=0;r<e;r++)nh[r]=have[r]; for(int r=0;r<e;r++) if(have[r]){uint64_t m=r; for(int c=1;c<=K[i];c++){m=(m*(P[i]%e))%e; nh[m]=1;}} for(int r=0;r<e;r++)have[r]=nh[r]; }
  return have[e-1];}
static int primeok(uint64_t n,int e){uint64_t P[20];int K[20];int k=fac(n,P,K);for(int i=0;i<k;i++) if(P[i]%e==(uint64_t)(e-1)) return 1; return 0;}
int main(int argc,char**argv){ uint64_t X=strtoull(argv[1],0,10); int S[]={3,7,11,15,19,23,27}; int ns=7;
  LIM=(27*X+1)/4+2; spf=calloc(LIM+1,4); for(uint64_t i=2;i<=LIM;i++) if(!spf[i]) for(uint64_t j=i;j<=LIM;j+=i) if(!spf[j]) spf[j]=i;
  int exc[6]={1,121,169,289,361,529}; long hard=0, ff[7]={0}, fp[7]={0}; uint64_t chk=1000000;
  for(uint64_t p=5;p<=X;p++){ if(spf[p]!=p) continue; int r=p%840,h=0; for(int i=0;i<6;i++) if(r==exc[i]) h=1; if(!h) continue; hard++;
    int okf=0,okp=0; for(int j=0;j<ns;j++){int e=S[j]; uint64_t n2=(p+e)/4,n1=(e*p+1)/4;
      if(!okf && (fullok(n2,e)||fullok(n1,e))) okf=1; if(!okp && (primeok(n2,e)||primeok(n1,e))) okp=1;
      if(!okf) ff[j]++; if(!okp) fp[j]++; }
    if(p+1>=chk && p<chk+840){} 
    if(p>=chk){ double L=log((double)chk); printf("x=%.0e hard=%ld\n",(double)chk,hard);
      for(int j=0;j<ns;j++) printf("  E=%2d fail_full=%8ld fail_primeonly=%8ld  full/hard=%.4f\n",S[j],ff[j],fp[j],(double)ff[j]/hard);
      chk*=10; }
  }
  double L=log((double)X); printf("x=%.0e hard=%ld\n",(double)X,hard);
  for(int j=0;j<ns;j++) printf("  E=%2d fail_full=%8ld fail_primeonly=%8ld  full/hard=%.4f\n",S[j],ff[j],fp[j],(double)ff[j]/hard);
}
