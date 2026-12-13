/* gshare.c -- Brief 71: which hard primes does a Lean theorem already cover?  [computed]
 *
 * For every prime p < X with p mod 840 in Mordell's classes {1,121,169,289,361,529} (all = 1 mod 24):
 *   ell(p) : least prime 5 <= l <= LMAX with p mod l in G_l (0 if none). G_l is read from the file
 *            written by gshare_gsets.py (= Lean gSet l). Lean: G_general gives ES p for such p.
 *   S7(p)  : 1 if p mod 892371480 is a unit square or one of the 2,720 classes of salez7Listed,
 *            i.e. salez_892371480 does NOT apply; 0 if it applies (Lean: ES p).
 * Output (stdout): per-decade counts, histograms, records; primes with ell = 0 to stderr-file.
 * Build: gcc -O3 -march=native -o gshare gshare.c     Usage: gshare X gsets.txt listed.txt nohit.txt
 * Sieve: each Mordell class c separately, n = c + 840 j, crossed off by every prime q <= sqrt(X).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <stdint.h>
typedef unsigned long long u64;
#define M7 892371480ULL
static int nl; static int lp[2000]; static unsigned char *G[2000];
static u64 *listed; static int nlisted;
static int qr(u64 x,int p){ x%=p; if(!x) return 0; u64 r=1,b=x; int e=(p-1)/2; while(e){ if(e&1) r=r*b%p; b=b*b%p; e>>=1;} return r==1; }
static int usq(u64 n){ /* n is a unit square mod 892371480 = 8*3*5*7*11*13*17*19*23 */
  if(n%8!=1||n%3!=1) return 0; int m5=n%5; if(m5!=1&&m5!=4) return 0;
  static const int ps[6]={7,11,13,17,19,23}; for(int i=0;i<6;i++) if(!qr(n,ps[i])) return 0; return 1; }
static int inlisted(u64 r){ int lo=0,hi=nlisted-1; while(lo<=hi){int m=(lo+hi)/2; if(listed[m]==r) return 1; if(listed[m]<r) lo=m+1; else hi=m-1;} return 0; }
static int cmpu(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b; return x<y?-1:x>y;}
#define ND 12
static const int LS[4]={13,61,1000,10000};
typedef struct { u64 N, S7, cov[4], left[4], leftS[4]; u64 maxl, maxp, maxlS, maxpS, none, noneS; } Dec;
int main(int argc,char**argv){
  u64 X=strtoull(argv[1],0,10);
  FILE*f=fopen(argv[2],"r"); int l,c; while(fscanf(f,"%d %d",&l,&c)==2){ lp[nl]=l; G[nl]=calloc(l,1); for(int i=0;i<c;i++){int r; if(fscanf(f,"%d",&r)!=1) return 3; G[nl][r]=1;} nl++; } fclose(f);
  f=fopen(argv[3],"r"); listed=malloc(8*4000); u64 v; while(fscanf(f,"%llu",&v)==1) listed[nlisted++]=v; fclose(f); qsort(listed,nlisted,8,cmpu);
  FILE*nh=fopen(argv[4],"w");
  fprintf(stderr,"G sets: %d primes up to %d; listed classes: %d\n",nl,lp[nl-1],nlisted);
  static const int EXC[6]={1,121,169,289,361,529};
  u64 J=X/840+1; unsigned char*s=malloc(J);
  int sq=(int)sqrt((double)X)+2; char*cs=calloc(sq+1,1);
  static Dec D[ND]; static u64 hist[2001], histS[2001];   /* index into lp, nl = none */
  u64 rec=0; /* global record list of ell */
  printf("# records of ell(p) over all hard primes, in increasing p\n# p\tell\tS7\n");
  /* collect primes by class, then process in increasing order: merge 6 classes via j loop */
  unsigned char*cls[6];
  for(int ci=0;ci<6;ci++){ cls[ci]=malloc(J); memset(cls[ci],1,J); u64 cc=EXC[ci];
    memset(cs,0,sq+1);
    for(int q=2;q<=sq;q++){ if(cs[q]) continue; for(long long m=(long long)q*q;m<=sq;m+=q) cs[m]=1;
      if(840%q==0) continue;
      /* j with cc + 840 j = 0 mod q:  j = -cc * inv(840) mod q */
      long long inv=1,b=840%q,e=q-2; while(e){ if(e&1) inv=inv*b%q; b=b*b%q; e>>=1;}
      long long j0=((q-(long long)(cc%q))%q)*inv%q;
      for(u64 j=j0;j<J;j+=q){ if(cc+840*j!=(u64)q) cls[ci][j]=0; }
    }
    if(cc==1) cls[ci][0]=0;
  }
  free(s);
  for(u64 j=0;j<J;j++) for(int ci=0;ci<6;ci++){ if(!cls[ci][j]) continue; u64 p=EXC[ci]+840*j; if(p>=X) continue;
    int d=0; u64 t=p; while(t>=10){t/=10;d++;}
    int idx=nl; for(int i=0;i<nl;i++){ if(G[i][p%lp[i]]){idx=i;break;} }
    int el= idx<nl? lp[idx]:0;
    u64 r=p%M7; int S7= usq(r)||inlisted(r);
    Dec*Q=&D[d]; Q->N++; Q->S7+=S7;
    for(int k=0;k<4;k++){ int cov= el && el<=LS[k]; Q->cov[k]+=cov; if(!cov){Q->left[k]++; if(S7) Q->leftS[k]++;} }
    hist[idx]++; if(S7) histS[idx]++;
    if(!el){ Q->none++; if(S7) Q->noneS++; fprintf(nh,"%llu\t%d\n",p,S7); }
    else { if((u64)el>Q->maxl){Q->maxl=el;Q->maxp=p;} if(S7&&(u64)el>Q->maxlS){Q->maxlS=el;Q->maxpS=p;}
      if((u64)el>rec){ rec=el; printf("R\t%llu\t%d\t%d\n",p,el,S7);} }
  }
  printf("# decade d = [10^d, 10^(d+1)); counts\n# d\tN\tS7\tcov13\tcov61\tcov1000\tcov10000\tleft13\tleft61\tleft1000\tleft10000\tleftS13\tleftS61\tleftS1000\tleftS10000\tmaxell\tat_p\tmaxellS7\tat_p\tnone\tnoneS7\n");
  for(int d=0;d<ND;d++){ Dec*Q=&D[d]; if(!Q->N) continue; printf("D\t%d\t%llu\t%llu",d,Q->N,Q->S7);
    for(int k=0;k<4;k++) printf("\t%llu",Q->cov[k]); for(int k=0;k<4;k++) printf("\t%llu",Q->left[k]); for(int k=0;k<4;k++) printf("\t%llu",Q->leftS[k]);
    printf("\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",Q->maxl,Q->maxp,Q->maxlS,Q->maxpS,Q->none,Q->noneS); }
  printf("# histogram of ell(p): ell\tall\tS7 (0 = none <= LMAX)\n");
  for(int i=0;i<=nl;i++) if(hist[i]) printf("H\t%d\t%llu\t%llu\n", i<nl?lp[i]:0, hist[i], histS[i]);
  fclose(nh); return 0; }
