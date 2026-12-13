/* Brief 114 heuristic main term: H(n) = sum over k,e>=1 with 4ke <= n+4k+e of w(k,e),
   w = Prob_{n prime, n ≡ 1 mod 24}[ n ≡ -e (mod 4k), n ≡ -4k (mod e) ]  (CRT local densities).
   Per dyadic box (i,j) and for min(k,e) >= n^theta.  argv[1] = n. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t gcd(uint64_t a,uint64_t b){while(b){uint64_t t=a%b;a=b;b=t;}return a;}
static uint32_t *spf;
/* g5(x) = prod_{l>=5, l^v || x} 1/phi(l^v); v3(x); v2(x) */
static double g5(uint64_t x){ double r=1; while(x%2==0)x/=2; while(x%3==0)x/=3;
  while(x>1){ uint64_t p=spf[x]; uint64_t pv=1; while(x%p==0){x/=p;pv*=p;} r/= (double)(pv/p*(p-1)); } return r; }
static int lg(uint64_t x){int r=0; while(x>1){x>>=1;r++;} return r;}
int main(int argc,char**argv){
  uint64_t n=strtoull(argv[1],0,10); uint64_t L=n/2+10;
  spf=calloc(L+1,4); for(uint64_t i=2;i<=L;i++) if(!spf[i]) for(uint64_t j=i;j<=L;j+=i) if(!spf[j]) spf[j]=i;
  double *gk=malloc(sizeof(double)*(L+1)); for(uint64_t x=1;x<=L;x++) gk[x]=g5(x);
  static double box[40][40]; double tot=0, big[6]={0}; double TH[6]={0.1,0.2,0.25,0.3,0.35,0.4}, th[6];
  for(int t=0;t<6;t++) th[t]=pow((double)n,TH[t]);
  for(uint64_t k=1;;k++){ if(4*k*3 > n+4*k+3) break;
    int v2=0; uint64_t kk=k; while(kk%2==0){kk/=2;v2++;} int a=2+v2; double w2 = a<=3?1.0: 4.0/(double)(1ULL<<(a-1));
    uint64_t emod = (a==2)?4:8; uint64_t eres = emod-1;      /* e ≡ -1 mod 4 or 8 */
    int v3=0; kk=k; while(kk%3==0){kk/=3;v3++;} double w3k = v3? 2.0/(2.0*pow(3,v3-1)) : 1.0;
    for(uint64_t e=eres; 4*k*e <= n+4*k+e; e+=emod){
      if(v3){ if(e%3!=2) continue; } /* 3|k: need e ≡ 2 mod 3 */
      double w3=w3k; if(e%3==0){ if(k%3!=2) continue; int u=0; uint64_t ee=e; while(ee%3==0){ee/=3;u++;} w3=2.0/(2.0*pow(3,u-1)); }
      if(gcd(k,e)!=1) continue;
      double w = w2*w3*gk[k]*gk[e];   /* l>=5 parts multiply since coprime */
      box[lg(k)][lg(e)]+=w; tot+=w; for(int t=0;t<6;t++) if(k>=th[t]&&e>=th[t]) big[t]+=w;
    } }
  printf("n %lu H %.4f big",n,tot); for(int t=0;t<6;t++) printf(" %.4f",big[t]); printf("\n");
  for(int i=0;i<40;i++)for(int j=0;j<40;j++) if(box[i][j]>0) printf("%d %d %.5f\n",i,j,box[i][j]);
}
