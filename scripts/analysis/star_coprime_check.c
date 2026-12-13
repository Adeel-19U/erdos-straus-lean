// Brief 79 check (computed): for tau <= 200, every Lemma-1 datum (a,c,d,k) with Z = 4kac - d an odd prime power l^t,
// l !| tau, Z | a + tau*c; counts data with l | abc. Result: 1642 exceptional pairs (= Brief 46 lists), none with l | abc.
// gcc -O2 star_coprime_check.c && ./a.out   (1.4 s)
// For tau<=TMAX, every Lemma-1 datum (a,c,d,k): d|a+c, Z=4kac-d, Z | a+tau*c, Z an odd prime power l^t, l !| tau.
// Report per exceptional pair (tau,l): #data total, #data with l !| abc (b=(a+c)/d), and classify the bad ones.
#include <stdio.h>
#include <stdlib.h>
#define TMAX 200
#define ZMAX 40000
int pp[ZMAX+1]; // smallest prime if prime power, else 0
long tot[TMAX+1][ZMAX+1], good[TMAX+1][ZMAX+1], badA[TMAX+1][ZMAX+1], badB[TMAX+1][ZMAX+1];
int main(){
  for(int z=2;z<=ZMAX;z++){ int n=z,p=0; for(int q=2;q*q<=n;q++) if(n%q==0){p=q;break;} if(!p) p=n; while(n%p==0) n/=p; pp[z]=(n==1)?p:0; }
  for(long a=1;;a++){ if(4*a-a-1>ZMAX) break;
   for(long c=1;;c++){ if(4*a*c-a-c>ZMAX) break;
    long s=a+c;
    for(long d=1;d<=s;d++){ if(s%d) continue; long b=s/d;
     for(long k=1;;k++){ long Z=4*k*a*c-d; if(Z>ZMAX) break; if(Z<2) continue;
      int l=pp[Z]; if(!l||l==2) continue;
      for(int tau=1;tau<=TMAX;tau++){ if(tau%l==0) continue; if((a+tau*c)%Z) continue;
        tot[tau][l]++;
        if(a%l && c%l && b%l) good[tau][l]++;
        else if(a%l==0||c%l==0) badA[tau][l]++; else badB[tau][l]++;
      }}}}}
  long pairs=0,onlybad=0;
  for(int tau=1;tau<=TMAX;tau++) for(int l=3;l<=ZMAX;l++) if(tot[tau][l]){ pairs++;
     if(!good[tau][l]){ onlybad++; printf("ONLYBAD tau=%d l=%d tot=%ld badA=%ld badB=%ld\n",tau,l,tot[tau][l],badA[tau][l],badB[tau][l]); }
  }
  long BA=0,BB=0; for(int tau=1;tau<=TMAX;tau++) for(int l=3;l<=ZMAX;l++){BA+=badA[tau][l];BB+=badB[tau][l];}
  for(int tau=1;tau<=TMAX;tau++) for(int l=3;l<=ZMAX;l++) if(tot[tau][l]) fprintf(stderr,"%d %d\n",tau,l);
  printf("pairs=%ld onlybad=%ld totalBadA=%ld totalBadB=%ld\n",pairs,onlybad,BA,BB);
}
