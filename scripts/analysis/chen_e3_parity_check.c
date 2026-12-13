// For hard primes p<=X: count N2=(p+3)/4 P-free (P = primes =2 mod 3, i.e. no prime factor q%3==2),
// N1=(3p+1)/4 P-free, both. Compare with X_r * V(z) normalisations at z = sqrt-ish.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static int EXC[6]={1,121,169,289,361,529};
int main(int argc,char**argv){
  long X=atol(argv[1]); long L=X+2;
  uint32_t *spf=calloc(L+1,4);
  for(long i=2;i<=L;i++) if(!spf[i]){ for(long j=i;j<=L;j+=i) if(!spf[j]) spf[j]=i; }
  long nh=0,c2=0,c1=0,cb=0;
  for(long p=2;p<=X;p++){
    if(spf[p]!=p) continue;
    int r=p%840,h=0; for(int k=0;k<6;k++) if(r==EXC[k]) h=1; if(!h) continue;
    nh++;
    long a=(p+3)/4,b=(3*p+1)/4; int ga=1,gb=1;
    while(a>1){long q=spf[a]; if(q%3==2){ga=0;break;} a/=q;}
    while(b>1){long q=spf[b]; if(q%3==2){gb=0;break;} b/=q;}
    c2+=ga;c1+=gb;cb+=ga&&gb;
  }
  // V for one shift sifted to z = N (all P-primes up to N): prod_{q in P, q != 2,5, q<z} (1-1/(q-1))
  double z2=sqrt((double)X/4), z1=sqrt(3.0*X/4); // P-free <=> no P-prime < sqrt(N) given even count? no: use z=N
  double V2=1,V1=1,Vb=1; long zz=(long)(X/4);
  for(long q=3;q<=(3*X)/4;q++){ if(spf[q]!=q||q%3!=2||q==5) continue;
     if(q<= X/4) V2*=1-1.0/(q-1); V1*=1-1.0/(q-1); if(q<=X/4) Vb*=1-2.0/(q-1); }
  printf("X=%ld hard=%ld N2free=%ld N1free=%ld both=%ld\n",X,nh,c2,c1,cb);
  printf("ratio N2free/(hard*V2(N2max)) = %.4f\n", c2/(nh*V2));
  printf("ratio N1free/(hard*V1(N1max)) = %.4f\n", c1/(nh*V1));
  printf("ratio both/(hard*Vb(x/4))     = %.4f\n", cb/(nh*Vb));
  return 0;}
