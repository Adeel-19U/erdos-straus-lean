/* Kill test for candidate C4 (corrected main term).  For each input n (prime or square), for each prime e = 3 mod 4,
   e <= EMAX, kinds II: N=(n+e)/4, I: N=(e n+1)/4:  S_e = #{d|N : d = -1 mod e},
   M_e = (tau(N) - sum_{d|N} (d/e)) / (e-1)   [principal + real character part],  M0_e = tau(N)/(e-1).
   Output per n: n, then for each threshold T in list: S_<=T  M*_<=T  M0_<=T. */
#include "common.h"
int main(int argc,char**argv){ int EMAX=atoi(argv[1]); sieve(3000000);
 int Ts[]={11,19,23,31,43,47,59,67,71,79,83,103}; int NT=12;
 u64 n; u64 q[64]; int a[64];
 while(scanf("%llu",&n)==1){ double S=0,M=0,M0=0; int ti=0; printf("%llu",n);
  for(u64 e=3;e<=(u64)EMAX;e+=4){ if(!isprime64(e))continue;
    while(ti<NT && (u64)Ts[ti]<e){printf("\t%.0f\t%.4f\t%.4f",S,M,M0);ti++;}
    for(int kind=0;kind<2;kind++){ u64 N = kind==0? (n+e)/4 : (e*n+1)/4; int k=factor(N,q,a);
      double tau=1,chi=1; for(int i=0;i<k;i++){if(q[i]==e)continue;tau*=a[i]+1; int l=legendre(q[i],e); double s=0,pw=1; for(int j=0;j<=a[i];j++){s+=pw;pw*=l;} chi*=s;}
      S+=cnt_div_m1(q,a,k,e); M+=(tau-chi)/(double)(e-1); M0+=tau/(double)(e-1);} }
  while(ti<NT){printf("\t%.0f\t%.4f\t%.4f",S,M,M0);ti++;}
  printf("\n"); }
}
