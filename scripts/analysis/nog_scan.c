/* nog_scan.c -- Brief 75: independent re-scan of Brief 71's table route.  [computed]
 * For every prime p < X with p mod 840 in Mordell's six classes, find the least prime 5 <= l <= L
 * with p mod l in G_l, where G_l is built here from the definition (not from Brief 71's files):
 *   G_l = { -e mod l, -1/e mod l : k in {1,2,3,6}, a | k, a' = k/a, e | a + a'l, e = -1 (mod 4k) }.
 * Primes with no such l <= L are printed (one per line) to the file argv[3].
 * Output on stdout: count of hard primes per decade and count with no l <= L per decade.
 * Build: gcc -O3 -march=native -fopenmp -o nog_scan nog_scan.c     Usage: nog_scan X L missfile */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64;
static int *lp; static int nl; static unsigned char **G;
static long long inv(long long a,long long m){long long g=m,x=0,x1=1,aa=a%m;while(aa){long long q=g/aa,t=g-q*aa;g=aa;aa=t;t=x-q*x1;x=x1;x1=t;}return ((x%m)+m)%m;}
int main(int argc,char**argv){
  u64 X=strtoull(argv[1],0,10); int L=atoi(argv[2]); FILE*mf=fopen(argv[3],"w");
  /* small primes */
  int S=(int)sqrt((double)X)+2; if(S<L+1)S=L+1;
  unsigned char*c=calloc(S+1,1); int*sp=malloc(sizeof(int)*S); int ns=0;
  for(int i=2;i<=S;i++){ if(c[i])continue; sp[ns++]=i; for(long long j=(long long)i*i;j<=S;j+=i)c[j]=1; }
  lp=malloc(sizeof(int)*ns); G=malloc(sizeof(void*)*ns); nl=0;
  static const int K[4]={1,2,3,6};
  for(int i=0;i<ns&&sp[i]<=L;i++){ int l=sp[i]; if(l<5)continue; unsigned char*g=calloc(l,1);
    for(int ki=0;ki<4;ki++){int k=K[ki]; for(int a=1;a<=k;a++){ if(k%a)continue; long long N=a+(long long)(k/a)*l;
      for(long long e=1;e<=N;e++){ if(N%e)continue; if(e%(4*k)!=4*k-1)continue;
        g[(l-e%l)%l]=1; g[(l-inv(e%l,l))%l]=1; } } }
    lp[nl]=l; G[nl]=g; nl++; }
  long long sz=0; for(int i=0;i<nl;i++){int s=0; for(int r=0;r<lp[i];r++) s+=G[i][r]; sz+=s;}
  fprintf(stderr,"tables: %d primes l<=%d, mean |G_l| %.3f\n",nl,L,(double)sz/nl);
  int cls[840]={0}; cls[1]=cls[121]=cls[169]=cls[289]=cls[361]=cls[529]=1;
  long long cnt[12]={0}, miss[12]={0};
  const u64 SEG=1ULL<<20; /* odd numbers per segment */
  u64 nseg=(X/2+SEG-1)/SEG;
  #pragma omp parallel
  { unsigned char*seg=malloc(SEG); long long lc[12]={0}, lm[12]={0};
    #pragma omp for schedule(dynamic,4)
    for(u64 s=0;s<nseg;s++){ u64 lo=s*SEG*2+1; /* numbers lo, lo+2, ... lo+2(SEG-1) */
      memset(seg,0,SEG);
      for(int i=1;i<ns;i++){ u64 q=sp[i]; if(q*q>lo+2*SEG)break; u64 st=q*q; if(st<lo){ st=((lo+q-1)/q)*q; if(!(st&1))st+=q; }
        for(u64 j=(st-lo)/2;j<SEG;j+=q) seg[j]=1; }
      for(u64 j=0;j<SEG;j++){ if(seg[j])continue; u64 p=lo+2*j; if(p>=X)break; if(p<1000)continue; if(!cls[p%840])continue;
        int d=0; u64 t=p; while(t>=10){t/=10;d++;} lc[d]++;
        int hit=0; for(int i=0;i<nl;i++){ if(G[i][p%lp[i]]){hit=1;break;} }
        if(!hit){ lm[d]++;
          #pragma omp critical
          fprintf(mf,"%llu\n",p); } } }
    #pragma omp critical
    for(int d=0;d<12;d++){cnt[d]+=lc[d];miss[d]+=lm[d];}
  }
  fclose(mf);
  long long T=0,M=0; for(int d=0;d<12;d++){ if(!cnt[d])continue; printf("[1e%d,1e%d)\t%lld\t%lld\n",d,d+1,cnt[d],miss[d]); T+=cnt[d]; M+=miss[d]; }
  printf("all\t%lld\t%lld\n",T,M); return 0; }
