/* es_descent.c -- Brief 112: descent from a minimal counterexample?  [computed]
 *
 * Reads primes p (one per line, p in Mordell's six classes mod 840) on stdin.  For each p:
 *   eII(p), eI(p): least e = 3 (mod 4) with a Type II / Type I witness (any a, b):
 *       II: ab | N_II(e) = (p+e)/4 and e | a+b ;  I: ab | N_I(e) = (ep+1)/4 and e | a+b
 *   n2(p), Pmin(p) (least ab over both kinds).
 * "Failing" (T,e): e < e_T(p), e = 3 mod 4.  For every failing (T,e) and every prime q | N_T(e):
 *   tag F record with the hardness of q: Mordell class of q mod 840, e1(q) = least e (either kind;
 *   e runs over e = -q mod 4, so q = 3 mod 4 has e1 = 1), Pmin(q) for Mordell q, and the lift test.
 * Baselines, same (T,e), same size:
 *   A: p' = a random prime in the same class mod 840 near p; factors q' of N_T(e)(p') with (q'/p') = 1.
 *   B: p' = a random prime = 1 mod 24 NOT in Mordell's classes near p; same.
 * Lift test (Brief 112 (2)): with m_q = modulus of a least-e witness of q and k = N/q, the class of p
 *   mod M (M = 4 k m_q, divided by gcd(e, .) for Type I) is forced by "q has that witness"; the lemma
 *   "q has this witness => p solvable" holds for the whole class iff p has a witness whose witOK
 *   modulus divides M.  We test that (lift), and the same with m from a random prime of q's size
 *   (control).  -1 = skipped (too many divisors).
 * Output lines:
 *   P p n2 eII eI Pmin
 *   F|A|B p T e q qr(q/p) mord(q) e1(q) eII(q) eI(q) Pmin(q) q<p lift lift_ctrl failsForP'
 * Build: gcc -O3 -march=native -o es_descent es_descent.c -lm ;  usage: es_descent seed < primes
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n); if(x==1||x==n-1)continue; int ok=0;
    for(int r=1;r<s;r++){x=mulmod(x,x,n); if(x==n-1){ok=1;break;}} if(!ok)return 0;} return 1;}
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
static int divs_from(int k,u64*pr,int*ex,u64*out,int cap){int c=1;out[0]=1;
  for(int i=0;i<k;i++){int c0=c;u64 pw=1;for(int e=1;e<=ex[i];e++){pw*=pr[i];for(int j=0;j<c0;j++){if(c>=cap)return -1;out[c++]=out[j]*pw;}}}return c;}
static int divisors(u64 n,u64*out,int cap){u64 pr[64];int ex[64];int k=factor(n,pr,ex);return divs_from(k,pr,ex,out,cap);}
static int jacobi(u64 a,u64 n){int t=1;a%=n;while(a){while(!(a&1)){a>>=1;u64 r=n&7;if(r==3||r==5)t=-t;}u64 x=a;a=n;n=x;if((a&3)==3&&(n&3)==3)t=-t;a%=n;}return n==1?t:0;}
static int cmpu(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static const int EXC[6]={1,121,169,289,361,529}; static char hard840[840];

/* witness at e of kind typ for prime n; returns modulus of the least-modulus witness found, 0 if none */
static u64 DV[200000];
static u64 wit_at(u64 n,long e,int typ){
  u64 m = typ==2 ? (n+e)/4 : (u64)(((u128)n*e+1)/4);
  int nd=divisors(m,DV,200000); if(nd<0)return 0; u64 best=0;
  for(int i=0;i<nd;i++){u64 a=DV[i]; u64 ma=m/a; for(int j=0;j<nd;j++){u64 b=DV[j]; if(b<a||ma%b)continue; if((a+b)%e==0){
        u128 M = typ==2 ? (u128)4*a*b : (u128)4*a*b*((a+b)/e); if(M>~0ULL)continue; if(!best||(u64)M<best)best=(u64)M; }}}
  return best;}
/* least e per kind (e = -n mod 4), cap; mod = least-modulus witness at e1 */
static void least_e(u64 n,long cap,long*eII,long*eI,u64*mod){
  *eII=-1;*eI=-1;*mod=0; if(n==2){*eII=*eI=1;*mod=4;return;}
  long e0 = (4 - n%4)%4; if(e0==0)e0=4; /* n odd: e0 in {1,3} */
  for(long e=e0;e<=cap&&(*eII<0||*eI<0);e+=4){
    if(*eII<0){u64 w=wit_at(n,e,2); if(w){*eII=e; if(!*mod)*mod=w; else if(*eI==e&&w<*mod)*mod=w;}}
    if(*eI<0){u64 w=wit_at(n,e,1); if(w){*eI=e; if(!*mod)*mod=w; else if(*eII==e&&w<*mod)*mod=w;}}
  }}
static int n2of(u64 p){for(int i=1;i<nsmall;i++)if(jacobi(smallp[i],p)==-1)return smallp[i];return -1;}
/* least ab (both kinds), n = 1 mod 4 prime; pruning ab QNR mod n */
static int LIM; static int *dstart,*dlist;
static void build_divs(int L){LIM=L; dstart=calloc(L+2,sizeof(int)); for(int d=1;d<=L;d++)for(int m=d;m<=L;m+=d)dstart[m+1]++;
  for(int i=1;i<=L+1;i++)dstart[i]+=dstart[i-1]; dlist=malloc(sizeof(int)*dstart[L+1]); int*pos=malloc(sizeof(int)*(L+1)); memcpy(pos,dstart,sizeof(int)*(L+1));
  for(int d=1;d<=L;d++)for(int m=d;m<=L;m+=d)dlist[pos[m]++]=d; free(pos);}
static long pmin(u64 p){
  for(long P=1;P<=LIM;P++){ if(jacobi(P,p)!=-1)continue; u64 M=4*(u64)P, r=p%M;
    for(int k=dstart[P];k<dstart[P+1];k++){u64 a=dlist[k]; u64 b=P/a; if(a>b)break; u64 s=a+b;
      u64 e=M-r; if(e<=s && s%e==0) return P;
      for(int t=dstart[s];t<dstart[s+1];t++){u64 e1=dlist[t]; if((e1&3)!=3)continue; if(((u128)r*e1+1)%M==0) return P;}}}
  return -1;}
/* does prime p (=1 mod 4) have a witness (either kind) whose witOK modulus divides M ? */
static u64 DM[60000], DS[4000];
static int has_wit_dividing(u64 p,u64 M){
  int nd=divisors(M,DM,60000); if(nd<0)return -1; qsort(DM,nd,sizeof(u64),cmpu);
  for(int i=0;i<nd;i++){u64 d=DM[i]; if(d%4)continue; u64 P=d/4; if(jacobi(P,p)!=-1)continue;
    u64 e2=4*P - p%(4*P);
    for(int j=0;j<nd&&DM[j]<=P;j++){u64 a=DM[j]; if(P%a)continue; u64 b=P/a; if(b<a)break; u64 s=a+b;
      if(s%e2==0) return 1;
      { int ns=divisors(s,DS,4000); if(ns<0)continue;
        for(int t=0;t<ns;t++){u64 c=DS[t]; u64 e1=s/c; if((e1&3)!=3)continue; if((M/d)%c)continue;
          if((((u128)p*s+c)%((u128)d*c))==0) return 1;}}}}
  return 0;}
static u64 rs=88172645463325252ULL; static u64 rnd(void){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static u64 prime_near_class(u64 p,int cls,int mordell){ /* cls: -1 any; mordell: 1 must be Mordell same class, 0 must be 1 mod 24 non-Mordell */
  for(;;){ u64 x = p - p/50 + rnd()%(p/25+1);
    if(mordell){ x = x - x%840 + (p%840); }
    else { x = x - x%24 + 1; }
    for(int t=0;t<20000;t++,x+= mordell?840:24){ if(!mordell && hard840[x%840])continue; if(isprime64(x)) return x; } }}
static void emit_q(char tag,u64 p,int T,long e,u64 N,u64 q,int fails){
  long qII,qI; u64 qm; least_e(q,4001,&qII,&qI,&qm);
  long e1q = qII<0?qI:(qI<0?qII:(qII<qI?qII:qI));
  int mord = (q%840<840)&&hard840[q%840]; long Pq = mord? pmin(q): -1;
  int lift=-2, liftc=-2;
  if(tag=='F' && qm){ u64 k=N/q;
    u128 M=(u128)4*k*qm;
    if(M < ((u128)1<<62)){ u64 Mm=(u64)M; if(T==1) Mm/=gcdu(Mm,e); lift=has_wit_dividing(p,Mm); }
    /* control: modulus from a random prime of q's size with q's residue mod 4 */
    u64 qr=q; if(q>100){ for(;;){ qr = q - q/10 + rnd()%(q/5+1); qr|=1; if(qr%4!=q%4)qr+=2; while(!isprime64(qr))qr+=4; if(qr!=q)break;} }
    long a1,a2; u64 cm; least_e(qr,4001,&a1,&a2,&cm);
    if(cm){ u128 M2=(u128)4*k*cm; if(M2<((u128)1<<62)){u64 Mm=(u64)M2; if(T==1)Mm/=gcdu(Mm,e); liftc=has_wit_dividing(p,Mm);} }
  }
  printf("%c %llu %d %ld %llu %d %d %ld %ld %ld %ld %d %d %d %d\n",tag,p,T,e,q,jacobi(q%p,p),mord,e1q,qII,qI,Pq,q<p,lift,liftc,fails);
}
static void records(char tag,u64 pp,int T,long e,int fails){
  u64 N = T==2 ? (pp+e)/4 : (u64)(((u128)pp*e+1)/4);
  u64 pr[64];int ex[64];int k=factor(N,pr,ex);
  for(int i=0;i<k;i++){ u64 q=pr[i]; if(q==2||e%q==0)continue;
    if(tag!='F' && jacobi(q%pp,pp)!=1)continue; emit_q(tag,pp,T,e,N,q,fails); }}
int main(int argc,char**argv){
  if(argc>1) rs ^= strtoull(argv[1],0,10)*0x9E3779B97F4A7C15ULL;
  for(int q=2;nsmall<400;q++){int ok=1;for(int d=2;d*d<=q;d++)if(q%d==0){ok=0;break;} if(ok)smallp[nsmall++]=q;}
  for(int i=0;i<6;i++)hard840[EXC[i]]=1; build_divs(120000);
  u64 p; while(scanf("%llu",&p)==1){
    long eII,eI; u64 m; least_e(p,4001,&eII,&eI,&m); long P=pmin(p);
    printf("P %llu %d %ld %ld %ld\n",p,n2of(p),eII,eI,P);
    for(int T=2;T>=1;T--){ long eT = T==2?eII:eI;
      for(long e=3;e<eT;e+=4){
        records('F',p,T,e,1);
        u64 pa=prime_near_class(p,0,1); records('A',pa,T,e, wit_at(pa,e,T)==0);
        u64 pb=prime_near_class(p,0,0); records('B',pb,T,e, wit_at(pb,e,T)==0);
      }}
    fflush(stdout);
  }
  return 0;}
