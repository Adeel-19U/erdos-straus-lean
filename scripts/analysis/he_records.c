/* he_records.c -- Brief 82: a_one.c (Brief 60) with a threshold mode.
 * Usage: he_records lo hi T  -> one line "p e0 e1II e1I" for every hard prime with e1 >= T.
 * Everything else is a_one.c unchanged.  [computed]
 *
 * Original header: a_one.c -- Brief 60: least e with an a = 1 divisor condition.  [computed]
 *
 * For every prime p in [lo, hi) with p mod 840 in Mordell's six classes, compute
 *   e0  : least e with C(II,e,a) or C(I,e,a) for some a > 0   (= least e of Brief 15)
 *   e1  : least e with C(II,e,1) or C(I,e,1)
 *         C(II,e,1): (p+e)/4 has a divisor d = -1 (mod e)
 *         C(I,e,1) : (e p+1)/4 has a divisor d = -1 (mod e)
 *   (and which kind gives e1: e1II = e1 if C(II,e1,1) holds, else -1; same for e1I)
 * C(T,e,a) is the definition in optimality/Optimality/CondFamilies.lean:
 *   a*d | N and e | a+d  (symmetric in a, d).
 * Only e = 3 (mod 4) can occur (Lean: hypHe_mod4), so e runs over 3, 7, 11, ...
 * Every condition found is re-checked from the definition before it is counted.
 *
 * Output: per-decade statistics and records on stdout; with a 3rd argument "all",
 * one line per prime "p e0 e1II e1I" instead.
 * Build: gcc -O3 -march=native -o a_one a_one.c -lm
 * Usage: a_one lo hi [all]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;

static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n); if(x==1||x==n-1)continue; int ok=0; for(int r=1;r<s;r++){x=mulmod(x,x,n); if(x==n-1){ok=1;break;}} if(!ok)return 0;}
  return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){ if(n%2==0)return 2; for(u64 c=1;;c++){ u64 y=2,x,g=1,q=1,ys=2; u64 m=128,r=1;
    do{ x=y; for(u64 i=0;i<r;i++) y=(mulmod(y,y,n)+c)%n; u64 k=0;
      do{ ys=y; for(u64 i=0;i<m&&i<r-k;i++){ y=(mulmod(y,y,n)+c)%n; q=mulmod(q, x>y?x-y:y-x, n);} g=gcdu(q,n); k+=m;}while(k<r&&g==1);
      r<<=1;}while(g==1);
    if(g==n){ do{ ys=(mulmod(ys,ys,n)+c)%n; g=gcdu(x>ys?x-ys:ys-x,n);}while(g==1);} if(g!=n)return g; }}
static int smallp[400]; static int nsmall=0;
static int factor(u64 n,u64*pr,int*ex){ int k=0;
  for(int i=0;i<nsmall&&(u64)smallp[i]*smallp[i]<=n;i++){u64 q=smallp[i]; if(n%q==0){int e=0;while(n%q==0){n/=q;e++;}pr[k]=q;ex[k]=e;k++;}}
  u64 st[64];int sp=0; if(n>1)st[sp++]=n;
  while(sp){u64 m=st[--sp]; if(m==1)continue; if(isprime64(m)){int f=-1;for(int i=0;i<k;i++)if(pr[i]==m)f=i; if(f>=0)ex[f]++; else{pr[k]=m;ex[k]=1;k++;} continue;}
    u64 d=rho(m); st[sp++]=d; st[sp++]=m/d;}
  return k;}
static int divisors(u64 n,u64*out){u64 pr[64];int ex[64];int k=factor(n,pr,ex);int c=1;out[0]=1;
  for(int i=0;i<k;i++){int c0=c;u64 pw=1;for(int e=1;e<=ex[i];e++){pw*=pr[i];for(int j=0;j<c0;j++)out[c++]=out[j]*pw;}}return c;}

/* C(T,e,a) with divisor d, straight from the Lean definition */
static int cond(int T,u64 p,u64 e,u64 a,u64 d){
  u128 X = T==2 ? (u128)p+e : (u128)e*p+1;
  if(X%4) return 0; u128 N=X/4;
  if(!a||!d||N%a) return 0; if((N/a)%d) return 0;
  return (a+d)%e==0;}

static u64 D[200000];
/* returns bit 1: some a (any) works, bit 2: a = 1 works */
static int test(int T,u64 p,u64 e,int want_any){
  u64 N = T==2 ? (p+e)/4 : (u64)(((u128)p*e+1)/4);
  int nd=divisors(N,D); int r=0;
  for(int i=0;i<nd;i++) if((D[i]+1)%e==0){ if(!cond(T,p,e,1,D[i])){fprintf(stderr,"CHECK FAIL a=1 %llu\n",p);exit(2);} r|=2; break;}
  if(r&2) return 3;
  if(!want_any) return 0;
  for(int i=0;i<nd;i++){u64 a=D[i]; u64 na=N/a; for(int j=0;j<nd;j++){u64 d=D[j]; if(d<a||na%d)continue; if((a+d)%e==0){
        if(!cond(T,p,e,a,d)){fprintf(stderr,"CHECK FAIL %llu\n",p);exit(2);} return 1;}}}
  return 0;}

#define NB 64
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: lo hi [all]\n");return 1;}
  u64 lo=strtoull(argv[1],0,10),hi=strtoull(argv[2],0,10); int all=argc>3&&!strcmp(argv[3],"all"); long thr=(argc>3&&!all)?atol(argv[3]):0;
  const long ECAP=10000000;
  for(int q=2;nsmall<400;q++){int ok=1;for(int d=2;d*d<=q;d++)if(q%d==0){ok=0;break;} if(ok)smallp[nsmall++]=q;}
  static const int EXC[6]={1,121,169,289,361,529}; char hard[840]={0}; for(int i=0;i<6;i++)hard[EXC[i]]=1;
  u64 sq=(u64)sqrt((double)hi)+2; char*cs=calloc(sq+1,1); int*bp=malloc(sizeof(int)*(sq/2+10)); int nb=0;
  for(u64 i=2;i<=sq;i++)if(!cs[i]){bp[nb++]=i;for(u64 j=i*i;j<=sq;j+=i)cs[j]=1;}
  const u64 SEG=1<<22; char*seg=malloc(SEG);
  /* statistics per decade */
  long cnt[20]={0}, eq[20]={0}; double s0[20]={0},s1[20]={0},slog[20]={0}; long mx0[20]={0},mx1[20]={0}; u64 mx1p[20]={0};
  long rec=0; /* record e1 */
  long h1[NB]={0}; /* histogram of e1 by bucket of (e1-3)/4: buckets 0..NB-2, last = overflow */
  long gap_by_e0[100]={0}; long maxe1_by_e0[100]={0}; long n_by_e0[100]={0};
  if(all) printf("p\te0\te1II\te1I\n"); else printf("# records of e1 (least e with an a = 1 condition)\n# p\te0\te1\te1II\te1I\n");
  for(u64 L=lo;L<hi;L+=SEG){u64 R=L+SEG<hi?L+SEG:hi; memset(seg,1,R-L);
    for(int i=0;i<nb;i++){u64 q=bp[i]; if(q*q>=R)break; u64 s=(L+q-1)/q*q; if(s<q*q)s=q*q; for(u64 j=s;j<R;j+=q)seg[j-L]=0;}
    for(u64 p=L;p<R;p++){ if(!seg[p-L]||p<2||!hard[p%840])continue;
      long e0=-1,e1II=-1,e1I=-1;
      for(long e=3;e<=ECAP&&e1II<0&&e1I<0;e+=4){
        if(e1II<0){int r=test(2,p,e,e0<0); if(r&1&&e0<0)e0=e; if(r&2)e1II=e;}
        if(e1I<0){int r=test(1,p,e,e0<0); if(r&1&&e0<0)e0=e; if(r&2)e1I=e;}
      }
      if(e1II<0&&e1I<0){fprintf(stderr,"NO a=1 condition with e <= %ld for p=%llu\n",ECAP,p);return 3;}
      long e1 = e1II<0?e1I:(e1I<0?e1II:(e1II<e1I?e1II:e1I));
      if(all){printf("%llu\t%ld\t%ld\t%ld\n",p,e0,e1II,e1I);continue;}
      if(thr){if(e1>=thr){printf("%llu\t%ld\t%ld\t%ld\t%ld\n",p,e0,e1,e1II,e1I);fflush(stdout);}continue;}
      int dc=(int)floor(log10((double)p)); cnt[dc]++; s0[dc]+=e0; s1[dc]+=e1; slog[dc]+=log((double)e1); if(e1==e0)eq[dc]++;
      if(e0>mx0[dc])mx0[dc]=e0; if(e1>mx1[dc]){mx1[dc]=e1;mx1p[dc]=p;}
      int bk=(int)((e1-3)/4); if(bk>NB-1)bk=NB-1; h1[bk]++;
      if(e0<400){int i=(int)(e0/4); n_by_e0[i]++; if(e1==e0)gap_by_e0[i]++; if(e1>maxe1_by_e0[i])maxe1_by_e0[i]=e1;}
      if(e1>rec){rec=e1; printf("%llu\t%ld\t%ld\t%ld\t%ld\n",p,e0,e1,e1II,e1I); fflush(stdout);}
    }
  }
  if(all||thr) return 0;
  printf("\n# per decade: decade primes mean_e0 max_e0 mean_e1 geomean_e1 max_e1 argmax_e1 share(e1==e0)\n");
  for(int d=0;d<20;d++) if(cnt[d]) printf("%d\t%ld\t%.3f\t%ld\t%.2f\t%.2f\t%ld\t%llu\t%.4f\n",d,cnt[d],s0[d]/cnt[d],mx0[d],s1[d]/cnt[d],exp(slog[d]/cnt[d]),mx1[d],mx1p[d],(double)eq[d]/cnt[d]);
  printf("\n# histogram of e1: e1 count (last line: e1 >= %d)\n",4*(NB-1)+3);
  for(int i=0;i<NB;i++) if(h1[i]) printf("%d\t%ld\n",4*i+3,h1[i]);
  printf("\n# by e0: e0 primes share(e1==e0) max_e1\n");
  for(int i=0;i<100;i++) if(n_by_e0[i]) printf("%d\t%ld\t%.4f\t%ld\n",4*i+3,n_by_e0[i],(double)gap_by_e0[i]/n_by_e0[i],maxe1_by_e0[i]);
  return 0;}
