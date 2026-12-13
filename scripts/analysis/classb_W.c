/* Brief 92: W(X) = prod over odd primes l <= X of (1 - omega(l)/l), omega(l) = number of distinct residues
   -p/q mod l over the 11 full r = p/q with l not dividing pq and (-pq/l) = -1; also sum omega(l)/l and
   (log X)^(11/2) * W(X) (should tend to a constant by Mertens in progressions).  usage: ./cbw K */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static const int P[11]={1,2,1,4,1,3,1,7,1,15,1}, Q[11]={1,1,2,1,4,1,3,1,7,1,15};
static int64_t pw(int64_t b,int64_t e,int64_t m){int64_t r=1;b%=m;while(e){if(e&1)r=r*b%m;b=b*b%m;e>>=1;}return r;}
int main(int c,char**v){int K=atoi(v[1]); int64_t X=1; for(int i=0;i<K;i++)X*=10;
  char*cp=calloc(X+1,1); double lw=0,sw=0; int64_t nx=1000;
  for(int64_t i=2;i*i<=X;i++) if(!cp[i]) for(int64_t j=i*i;j<=X;j+=i) cp[j]=1;
  for(int64_t l=3;l<=X;l+=2){ if(!cp[l]){ int64_t om[11]; int w=0;
      for(int f=0;f<11;f++){ int64_t pq=(int64_t)P[f]*Q[f]; if(pq%l==0) continue;
        if(pw((l-pq%l)%l,(l-1)/2,l)!=l-1) continue;
        int64_t r=(l-P[f]%l)%l*pw(Q[f]%l,l-2,l)%l; int new=1; for(int i=0;i<w;i++) if(om[i]==r) new=0; if(new) om[w++]=r; }
      lw+=log1p(-(double)w/l); sw+=(double)w/l; }
    if(l+1==nx||l==nx-1||(l>=nx)){ printf("X=1e%d  W=%.4e  sum w/l=%.4f  5.5*loglogX=%.4f  W*(logX)^5.5=%.4f\n",(int)round(log10(nx)),exp(lw),sw,5.5*log(log((double)nx)),exp(lw)*pow(log((double)nx),5.5)); nx*=10; } }
  return 0;}
