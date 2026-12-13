/* Brief 91: independent recount of Brief 71's coverage table, written from the Lean statements.
   usage: gcheck N gsets.txt listed.txt nohit_out.tsv > out.txt
   - hard primes: primes p < N with p mod 840 in {1,121,169,289,361,529}; sieved class by class
     (n = c + 840 j, crossing out multiples of each prime q <= sqrt N with q >= 11).
   - G (G_general): ell(p) = least prime ell in gsets.txt with p mod ell in gSet ell (0 = none listed).
   - S7 (salez_892371480): p is "S7-left" iff p mod M is a unit square (bitmap built by squaring every
     a < M coprime to M, i.e. the hypothesis hsq literally) or p mod M is in the listed classes. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef long long ll; typedef unsigned long long ull;
#define M 892371480ULL
static const int CL[6]={1,121,169,289,361,529};
static int NL; static int ells[2000]; static unsigned char *gbit[2000];
static unsigned char *usq; static unsigned char *lst;
static int cmpll(const void*a,const void*b){ ll x=*(ll*)a,y=*(ll*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  ll N=atoll(argv[1]);
  /* G sets */
  FILE*f=fopen(argv[2],"r"); char line[1<<20];
  while(fgets(line,sizeof line,f)){ char*p=line; int l=strtol(p,&p,10); ells[NL]=l; gbit[NL]=calloc(l,1);
    for(;;){ char*q; long r=strtol(p,&q,10); if(q==p) break; gbit[NL][r]=1; p=q; } NL++; }
  fclose(f); int LMAX=ells[NL-1];
  /* unit squares mod M */
  usq=calloc(M,1); { static const int P9[9]={2,3,5,7,11,13,17,19,23};
    for(ull a=0;a<M;a++){ int ok=1; for(int i=0;i<9;i++) if(a%P9[i]==0){ ok=0; break; } if(ok) usq[(a*a)%M]=1; } }
  ll nus=0; for(ull r=0;r<M;r++) nus+=usq[r];
  lst=calloc(M,1); f=fopen(argv[3],"r"); ll x; int nlst=0; while(fscanf(f,"%lld",&x)==1){ lst[x]=1; nlst++; } fclose(f);
  ll overlap=0; for(ull r=0;r<M;r++) if(usq[r]&&lst[r]) overlap++;
  printf("# unit squares mod M: %lld; listed: %d; listed that are unit squares: %lld\n",nus,nlst,overlap);
  /* sieve primes q <= sqrt N */
  ll Q=(ll)sqrt((double)N)+2; unsigned char*sp=calloc(Q+1,1); ll*qs=malloc(sizeof(ll)*Q); int nq=0;
  for(ll i=2;i<=Q;i++) if(!sp[i]){ qs[nq++]=i; for(ll j=i*i;j<=Q;j+=i) sp[j]=1; }
  /* collect hard primes */
  ll cap=20000000; ll*hp=malloc(sizeof(ll)*cap); ll nh=0;
  for(int ci=0;ci<6;ci++){ ll c=CL[ci]; ll J=(N-1-c)/840+1; unsigned char*comp=calloc(J,1);
    for(int i=0;i<nq;i++){ ll q=qs[i]; if(q<11) continue; if(q*q>N) break;
      /* j with c+840j == 0 mod q */
      ll inv=1, b=840%q, e=q-2; while(e){ if(e&1) inv=inv*b%q; b=b*b%q; e>>=1; }
      ll j0=((q - c%q)%q)*inv%q;
      for(ll j=j0;j<J;j+=q){ if(c+840*j!=q) comp[j]=1; } }
    for(ll j=0;j<J;j++){ ll n=c+840*j; if(n<2||comp[j]) continue; hp[nh++]=n; }
    free(comp); }
  qsort(hp,nh,sizeof(ll),cmpll);
  /* stats */
  enum{ND=11}; ll Nd[ND]={0},S7[ND]={0},S7sq[ND]={0},S7ls[ND]={0},left[ND][4]={{0}},leftS[ND][4]={{0}},maxl[ND]={0},maxp[ND]={0},maxlS[ND]={0},maxpS[ND]={0},none[ND]={0},noneS[ND]={0};
  int Ls[4]={13,61,1000,10000}; ll *hist=calloc(LMAX+1,sizeof(ll)),*histS=calloc(LMAX+1,sizeof(ll));
  FILE*fo=fopen(argv[4],"w"); fprintf(fo,"p\tS7\n");
  int rec=0; printf("# records of ell(p) <= %d, increasing p\n",LMAX);
  for(ll i=0;i<nh;i++){ ll p=hp[i]; int d=0; for(ll t=p;t>=10;t/=10) d++;
    ull r=p%M; int sq=usq[r], ls=lst[r], s7=sq||ls;
    int lp=0; for(int k=0;k<NL;k++) if(gbit[k][p%ells[k]]){ lp=ells[k]; break; }
    Nd[d]++; S7[d]+=s7; S7sq[d]+=sq; S7ls[d]+=(ls&&!sq);
    for(int k=0;k<4;k++){ int miss=(lp==0||lp>Ls[k]); left[d][k]+=miss; leftS[d][k]+=(miss&&s7); }
    if(lp==0){ none[d]++; noneS[d]+=s7; fprintf(fo,"%lld\t%d\n",p,s7); }
    else { hist[lp]++; if(s7) histS[lp]++;
      if(lp>maxl[d]){ maxl[d]=lp; maxp[d]=p; } if(s7&&lp>maxlS[d]){ maxlS[d]=lp; maxpS[d]=p; }
      if(lp>rec){ rec=lp; printf("R\t%lld\t%d\t%d\n",p,lp,s7); } } }
  fclose(fo);
  printf("# d N S7 cov13 cov61 cov1000 cov10000 left13 left61 left1000 left10000 leftS13 leftS61 leftS1000 leftS10000 maxell at_p maxellS7 at_p none noneS7\n");
  for(int d=0;d<ND;d++){ if(!Nd[d]) continue; printf("D\t%d\t%lld\t%lld",d,Nd[d],S7[d]);
    for(int k=0;k<4;k++) printf("\t%lld",Nd[d]-left[d][k]); for(int k=0;k<4;k++) printf("\t%lld",left[d][k]); for(int k=0;k<4;k++) printf("\t%lld",leftS[d][k]);
    printf("\t%lld\t%lld\t%lld\t%lld\t%lld\t%lld\n",maxl[d],maxp[d],maxlS[d],maxpS[d],none[d],noneS[d]); }
  printf("# split of S7-left: d N S7left unit_square listed_not_square\n");
  for(int d=0;d<ND;d++) if(Nd[d]) printf("SPLIT\t%d\t%lld\t%lld\t%lld\t%lld\n",d,Nd[d],S7[d],S7sq[d],S7ls[d]);
  printf("# histogram ell all S7\n"); for(int l=0;l<=LMAX;l++) if(hist[l]) printf("H\t%d\t%lld\t%lld\n",l,hist[l],histS[l]);
  printf("# total hard primes %lld\n",nh); return 0; }
