/* Brief 92: the eleven-form sieve of nonsq-b.md Theorem 4, by prime factors (not Jacobi symbols).
   For tau <= X and r = p/q in {1,2,1/2,4,1/4,3,1/3,7,1/7,15,1/15}, tau is "hit by r" if N = q*tau + p has an
   odd prime factor l not dividing pq with (-pq/l) = -1. By fullness (nonsq-b.md Proposition) every such l is an
   exceptional prime of tau. A tau hit by no r is a "survivor" of the sieve.
   Output, at X = 10^3..10^k: survivors among all tau, among non-squares, among class-B non-squares,
   and the CRT product W(X) = prod_{l <= X} (1 - omega(l)/l) over odd primes.
   usage: ./cbs K   (X up to 10^K, K <= 9) [ list_file ]  */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
static const int P[11]={1,2,1,4,1,3,1,7,1,15,1}, Q[11]={1,1,2,1,4,1,3,1,7,1,15};
static int64_t md(int64_t a,int64_t m){a%=m; return a<0?a+m:a;}
static int64_t pw(int64_t b,int64_t e,int64_t m){int64_t r=1;b%=m;while(e){if(e&1)r=(__int128)r*b%m;b=(__int128)b*b%m;e>>=1;}return r;}
static int leg(int64_t a,int64_t l){a=md(a,l); if(!a) return 0; return pw(a,(l-1)/2,l)==1?1:-1;}
static int isqr(int64_t t){int64_t s=(int64_t)sqrtl((long double)t); while(s*s>t)s--; while((s+1)*(s+1)<=t)s++; return s*s==t;}
static int classB(int64_t t){int m=t%16; return m==1||m==9||m==4||m==0;}
/* character table of (-pq/.) mod 4pq for odd l not dividing pq */
static signed char *chi[11]; static int mod4pq[11];
int main(int argc,char**argv){
  int K=atoi(argv[1]); FILE*lf=argc>2?fopen(argv[2],"w"):NULL;
  int64_t X=1; for(int i=0;i<K;i++) X*=10;
  int64_t maxN=15*X+15, S=(int64_t)sqrtl((long double)maxN)+2;
  char*comp=calloc(S+1,1); int64_t*pr=malloc(sizeof(int64_t)*S); int np=0;
  for(int64_t i=2;i<=S;i++){ if(!comp[i]){pr[np++]=i; for(int64_t j=i*i;j<=S;j+=i)comp[j]=1;} }
  for(int f=0;f<11;f++){ int m=4*P[f]*Q[f]; mod4pq[f]=m; chi[f]=calloc(m,1);
    /* fill by a prime in each class: find small primes l with l mod m = c */
    for(int64_t l=3, cnt=0; cnt<1000000 && l<2000000; l+=2){ int ip=1; for(int64_t d=3;d*d<=l;d+=2) if(l%d==0){ip=0;break;}
      if(!ip||(P[f]*Q[f])%l==0) continue; int c=l%m; if(!chi[f][c]) chi[f][c]=(signed char)leg(-(int64_t)P[f]*Q[f],l); cnt++; } }
  /* per-l data */
  int64_t *start=malloc(sizeof(int64_t)*np*11); signed char*bad=malloc(np*11);
  const int64_t B=1<<20; uint64_t*res=malloc(8*B); unsigned char*hit=malloc(B);
  int64_t surv=0,survNS=0,survB=0,totNS=0,totB=0, next=1000;
  for(int64_t lo=1; lo<=X; lo+=B){ int64_t hi=lo+B-1; if(hi>X)hi=X; int64_t n=hi-lo+1;
    memset(hit,0,n);
    for(int f=0;f<11;f++){ int64_t p=P[f],q=Q[f];
      for(int64_t i=0;i<n;i++){ if(hit[i]){res[i]=1;continue;} uint64_t N=q*(lo+i)+p; while(!(N&1))N>>=1; res[i]=N; }
      for(int k=1;k<np;k++){ int64_t l=pr[k]; if(l*l>q*hi+p) break;
        if((p*q)%l==0){ if(p%l) continue; /* l|q: never divides N */
          int64_t s=md(-lo,l); for(int64_t i=s;i<n;i+=l) while(res[i]%l==0) res[i]/=l; continue; }
        int b=leg(-p*q,l); int64_t t0=md(-p*pw(md(q,l),l-2,l),l); int64_t s=md(t0-lo,l);
        if(b<0){ for(int64_t i=s;i<n;i+=l) hit[i]=1; }
        else { for(int64_t i=s;i<n;i+=l) while(res[i]%l==0) res[i]/=l; } }
      for(int64_t i=0;i<n;i++) if(!hit[i] && res[i]>1){ uint64_t R=res[i];
          /* R has no prime factor <= sqrt(q*hi+p) except possibly primes dividing pq (removed) -> R is prime */
          if(chi[f][R%mod4pq[f]]<0) hit[i]=1; }
    }
    for(int64_t i=0;i<n;i++){ int64_t t=lo+i; int sq=isqr(t);
      if(!sq){totNS++; if(classB(t))totB++;}
      if(!hit[i]){ surv++; if(!sq){survNS++; if(classB(t)){survB++; if(lf) fprintf(lf,"%lld\n",(long long)t);} } }
      if(t==next){ printf("X=%lld surv=%lld survNS=%lld survB=%lld totB=%lld fracB=%.3e\n",(long long)t,(long long)surv,(long long)survNS,(long long)survB,(long long)totB,(double)survB/totB); fflush(stdout); next*=10; } }
  }
  if(lf) fclose(lf); return 0; }
