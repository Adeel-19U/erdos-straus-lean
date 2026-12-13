/* he_emp.c -- Brief 66: per-e failure vectors of the a = 1 condition.  [computed]
 *
 * For hard primes p (p mod 840 in Mordell's six classes) in [lo, hi), taking every stride-th one,
 * and every e = 3, 7, ..., EMAX:
 *   sII(e) = 1 iff (p+e)/4  has a divisor d = -1 (mod e)   [C(II,e,1)]
 *   sI(e)  = 1 iff (ep+1)/4 has a divisor d = -1 (mod e)   [C(I,e,1)]
 * Factoring code from a_one.c (Brief 60).  Output (stdout):
 *   per e: e, n, fail_II, fail_I, fail_both, and the hazard: #(fail at e | fail all e'<e) / #(fail all e'<e)
 *   per E: S(E) = #{p : no a=1 condition with e <= E} / n  and prod_{e<=E} marginal fail_both
 *   pairwise: corr of fail_both(e) and fail_both(e') for e, e' <= 23
 * Usage: he_emp lo hi stride EMAX
 */
#include <stdio.h>
#include <stdlib.h>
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
static int has_m1(u64 N,u64 e){u64 pr[64];int ex[64];int k=factor(N,pr,ex);
  /* divisor residues mod e; stop at -1 */
  static u64 R[1<<16]; int c=1; R[0]=1%e;
  for(int i=0;i<k;i++){int c0=c; u64 q=pr[i]%e, pw=1; for(int t=1;t<=ex[i];t++){pw=pw*q%e; for(int j=0;j<c0;j++){u64 r=R[j]*pw%e; if(r==e-1)return 1; if(c<(1<<16))R[c++]=r;}}}
  return 0;}
#define MAXE 1024
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage: lo hi stride EMAX\n");return 1;}
  u64 lo=strtoull(argv[1],0,10),hi=strtoull(argv[2],0,10); long stride=atol(argv[3]); int EMAX=atoi(argv[4]);
  int NE=(EMAX-3)/4+1; if(NE>MAXE/4)NE=MAXE/4;
  for(int q=2;nsmall<400;q++){int ok=1;for(int d=2;d*d<=q;d++)if(q%d==0){ok=0;break;} if(ok)smallp[nsmall++]=q;}
  static const int EXC[6]={1,121,169,289,361,529}; char hard[840]={0}; for(int i=0;i<6;i++)hard[EXC[i]]=1;
  u64 sq=(u64)sqrt((double)hi)+2; char*cs=calloc(sq+1,1); int*bp=malloc(sizeof(int)*(sq/2+10)); int nb=0;
  for(u64 i=2;i<=sq;i++)if(!cs[i]){bp[nb++]=i;for(u64 j=i*i;j<=sq;j+=i)cs[j]=1;}
  const u64 SEG=1<<22; char*seg=malloc(SEG);
  long n=0, fII[256]={0}, fI[256]={0}, fB[256]={0}, haz_den[256]={0}, haz_num[256]={0}, surv[256]={0};
  static long pair[8][8]; long cnt=0;
  for(u64 L=lo;L<hi;L+=SEG){u64 R=L+SEG<hi?L+SEG:hi; memset(seg,1,R-L);
    for(int i=0;i<nb;i++){u64 q=bp[i]; if(q*q>=R)break; u64 s=(L+q-1)/q*q; if(s<q*q)s=q*q; for(u64 j=s;j<R;j+=q)seg[j-L]=0;}
    for(u64 p=L;p<R;p++){ if(!seg[p-L]||p<2||!hard[p%840])continue; if((cnt++)%stride)continue;
      n++; int alive=1; int fb[256];
      for(int i=0;i<NE;i++){u64 e=4*i+3;
        int a=has_m1((p+e)/4,e), b=has_m1((u64)(((u128)e*p+1)/4),e);
        if(!a)fII[i]++; if(!b)fI[i]++; fb[i]=(!a&&!b); if(fb[i])fB[i]++;
        if(alive){haz_den[i]++; if(fb[i])haz_num[i]++; else alive=0;}
        if(alive)surv[i]++;}
      for(int i=0;i<8;i++)for(int j=0;j<8;j++)if(fb[i]&&fb[j])pair[i][j]++;
    }}
  printf("# he_emp %s %s stride %ld: n = %ld hard primes\n# e\tfail_II\tfail_I\tfail_both\thazard\tS(e)\tprod_marg\n",argv[1],argv[2],stride,n);
  double prod=1;
  for(int i=0;i<NE;i++){prod*=(double)fB[i]/n;
    printf("%d\t%.6f\t%.6f\t%.6f\t%.6f\t%.3e\t%.3e\n",4*i+3,(double)fII[i]/n,(double)fI[i]/n,(double)fB[i]/n,haz_den[i]?(double)haz_num[i]/haz_den[i]:NAN,(double)surv[i]/n,prod);}
  printf("# pair ratio P(fail e & fail e')/(P(fail e)P(fail e')) for e,e' in 3..31\n");
  for(int i=0;i<8;i++){for(int j=0;j<8;j++)printf("%.3f\t",(double)pair[i][j]*n/((double)fB[i]*fB[j]));printf("\n");}
  return 0;}
