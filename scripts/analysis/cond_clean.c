/* cond_clean.c -- Brief 85: data for HypE / HypQ / HypEQ (notes/cond-clean.md).  [computed]
 *
 * For every hard prime p in [lo, hi) (p prime, p mod 840 in {1,121,169,289,361,529}):
 *   admissible e : prime e = 3 (mod 4) with (p/e) = -1   (Legendre symbol)
 *   good e       : admissible and N = (p+e)/4 has a PRIME factor q = -1 (mod e)
 *   eE  = least admissible e                 (HypE needs B(p) >= eE)
 *   okL = whether eE is good                 (HypQ restricted to the least admissible e)
 *   eQ  = least good e  (0 if none <= EMAX)  (HypEQ needs B(p) >= eQ)
 *   kQ  = 1-based index of eQ among the admissible e of p
 * N is factored completely: trial division up to N^(1/3), then the cofactor (at most two primes)
 * by Miller-Rabin (deterministic for 64 bit) and Pollard rho.
 *
 * usage: cond_clean lo hi [all|least]  (all: one line per prime; least: test only the least admissible e,
 *        so eQ/kQ are reported only when it is good; default: summary only)
 *        cond_clean lo hi MODE div : 'good' means some DIVISOR d = -1 (mod e) of (p+e)/4 (HypED), MODE any word
 * build: gcc -O3 -march=native -o cond_clean cond_clean.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef uint64_t u64; typedef unsigned __int128 u128;
#define EMAX 100000
static int *sp; static int nsp;   /* small primes */

static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){
  if(n<2)return 0; static const u64 B[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%B[i]==0)return n==B[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powm(B[i],d,n);if(x==1||x==n-1)continue;int ok=0;
    for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}} if(!ok)return 0;}
  return 1;}
static u64 gcd64(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){
  for(u64 c=1;;c++){u64 x=2,y=2,d=1;
    while(d==1){x=(mulm(x,x,n)+c)%n;y=(mulm(y,y,n)+c)%n;y=(mulm(y,y,n)+c)%n;d=gcd64(x>y?x-y:y-x,n);}
    if(d!=n)return d;}}
/* prime factors of n (distinct) into f[], returns count */
static int ex[64];
static int factor(u64 n,u64*f){
  int k=0;
  for(int i=0;i<nsp;i++){u64 q=sp[i]; if(q*q*q>n)break; if(n%q==0){f[k]=q;ex[k]=0;while(n%q==0){n/=q;ex[k]++;}k++;}}
  if(n==1)return k;
  if(isprime64(n)){f[k]=n;ex[k++]=1;return k;}
  /* n has no factor <= its cube root (trial bound), so n = r*s, both prime, or r^2 */
  u64 r=rho(n), s=n/r;
  if(!isprime64(r)||!isprime64(s)){ /* fall back: full trial division (never expected) */
    fprintf(stderr,"unexpected cofactor %llu\n",(unsigned long long)n); exit(2);}
  if(s!=r){f[k]=r;ex[k++]=1;f[k]=s;ex[k++]=1;} else {f[k]=r;ex[k++]=2;} return k;}
/* does some divisor of prod f[j]^ex[j] lie in the class -1 mod e? */
static int divgood(u64*f,int nf,u64 e){
  static u64 R[1<<16]; int nr=1; R[0]=1%e;
  for(int j=0;j<nf;j++){int m=nr; u64 pw=1; for(int t=1;t<=ex[j];t++){pw=pw*(f[j]%e)%e; for(int i=0;i<m;i++){R[nr++]=R[i]*pw%e;}}}
  for(int i=0;i<nr;i++) if(R[i]==e-1) return 1; return 0;}

static int legendre(u64 a,u64 p){ u64 x=powm(a%p,(p-1)/2,p); return x==1?1:(x==0?0:-1);}

int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: cond_clean lo hi [all]\n");return 1;}
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10); int all=argc>3 && !strcmp(argv[3],"all"), leastonly=argc>3 && !strcmp(argv[3],"least"), dmode=argc>4 && !strcmp(argv[4],"div");
  /* small primes up to max(EMAX, cbrt-ish of hi) and sqrt(hi) for the segmented sieve */
  u64 lim=(u64)sqrt((double)hi)+2; if(lim<EMAX+10)lim=EMAX+10;
  char*c=calloc(lim+1,1); sp=malloc(sizeof(int)*(lim/2+10)); nsp=0;
  for(u64 i=2;i<=lim;i++){if(!c[i]){sp[nsp++]=i;for(u64 j=i*i;j<=lim;j+=i)c[j]=1;}}
  static const int EXC[6]={1,121,169,289,361,529};
  u64 cnt=0,okL=0,maxE=0,maxEp=0,maxQ=0,maxQp=0,none=0; u64 histk[8]={0}; u64 histE[64]={0};
  const u64 SEG=1<<22; char*seg=malloc(SEG);
  for(u64 base=lo;base<hi;base+=SEG){
    u64 top=base+SEG; if(top>hi)top=hi; memset(seg,1,top-base);
    for(int i=0;i<nsp;i++){u64 q=sp[i]; if(q*q>=top)break; u64 st=(base+q-1)/q*q; if(st<q*q)st=q*q;
      for(u64 j=st;j<top;j+=q)seg[j-base]=0;}
    for(u64 p=base;p<top;p++){ if(!seg[p-base]||p<2)continue; int r=p%840,h=0;
      for(int t=0;t<6;t++)if(r==EXC[t])h=1; if(!h)continue;
      cnt++; u64 eE=0,eQ=0; int k=0,ok=0;
      for(int i=0;i<nsp && sp[i]<=EMAX;i++){ u64 e=sp[i]; if(e%4!=3)continue;
        if(legendre(p,e)!=-1)continue;   /* (p/e) = -1 */
        k++; if(!eE)eE=e;
        u64 N=(p+e)/4, f[64]; int nf=factor(N,f), good=0;
        if(dmode) good=divgood(f,nf,e); else for(int j=0;j<nf;j++) if((f[j]+1)%e==0){good=1;break;}
        if(eE==e) ok=good;
        if(good){eQ=e;break;}
        if(leastonly)break; }
      if(ok)okL++;
      if(eE>maxE){maxE=eE;maxEp=p;} { int b=0; while((1ull<<(b+1))<=eE)b++; histE[b]++; }
      if(!eQ){none++; if(all)printf("%llu\t%llu\t%d\t0\t0\n",(unsigned long long)p,(unsigned long long)eE,ok); continue;}
      if(eQ>maxQ){maxQ=eQ;maxQp=p;} histk[k<7?k:7]++;
      if(all)printf("%llu\t%llu\t%d\t%llu\t%d\n",(unsigned long long)p,(unsigned long long)eE,ok,(unsigned long long)eQ,k);
    }
  }
  printf("# range [%llu,%llu): hard primes %llu\n",(unsigned long long)lo,(unsigned long long)hi,(unsigned long long)cnt);
  printf("# least admissible e works (HypQ at eE): %llu\n",(unsigned long long)okL);
  printf("# max eE %llu at p=%llu; max eQ %llu at p=%llu; no good e <= %d: %llu\n",
    (unsigned long long)maxE,(unsigned long long)maxEp,(unsigned long long)maxQ,(unsigned long long)maxQp,EMAX,(unsigned long long)none);
  printf("# kQ histogram (1..6, >=7):"); for(int i=1;i<8;i++)printf(" %llu",(unsigned long long)histk[i]); printf("\n");
  printf("# eE histogram by floor(log2):"); for(int i=0;i<12;i++)printf(" %d:%llu",i,(unsigned long long)histE[i]); printf("\n");
  return 0;}
