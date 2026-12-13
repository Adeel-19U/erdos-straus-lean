/* Brief 120: per-prime existence objects (continued fractions, Pell, Fermat) as witness sources.
   Input (stdin): one hard prime per line.  Args: maxcand seed emax_pell
   For each p:
     oracles propose moduli e (e = 3 mod 4, e >= 3):
       A  : Q-values of the CF of sqrt(p)            (|x^2 - p y^2| over one period)
       A2 : divisors = 3 mod 4 of those Q-values
       B  : Q-values of the CF of sqrt(p)/2          (|4x^2 - p y^2|)
       C  : Q-values of the CF of (1+sqrt(p))/2      (fundamental unit expansion)
       D1 : e <= emax_pell with e | x, (x,y) the fundamental solution of x^2 - p y^2 = -1
       D2 : e <= emax_pell with e | x - y or e | x + y
       D3 : e <= emax_pell with x = +-1 (mod e)
       F  : Fermat p = a^2 + b^2: values a, b, a+b, |a-b| and their divisors, = 3 mod 4
     For every candidate e (up to maxcand per oracle, random subset) test witness existence
     of kind II (N=(p+e)/4) and kind I (N=(ep+1)/4): -1 in R(N) mod e (notes/es-zerosum.md sec. 1).
     Control: 4 random e' from the stratum of e for the same p:
        same e mod 8, |e'-e| <= max(0.15e,24) (symmetric about e), same primality, same Jacobi (p/e'),
        same "every prime factor l of e' has (p/l) = +1" flag,
        same gcd(e', 3*5*7*11*13), same number of distinct prime factors.
     Output per candidate: oracle p e kind hitII hitI ctrlII ctrlI(avg of 4) jac allsplit
   Divisor-source test (a = 1 and general a): for every divisor pair a*d | Q (A-values), every e | a+d with
     e = 3 mod 4: is a*d | N_II(e) or N_I(e)? counted and printed as "DIV p tested hits".
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef __uint128_t u128; typedef long long i64;

static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1%m;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){if(n<2)return 0;static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;
  for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rng=88172645463325252ULL; static u64 xr(void){rng^=rng<<13;rng^=rng>>7;rng^=rng<<17;return rng;}
static u64 rho(u64 n){if(n%2==0)return 2;for(;;){u64 c=xr()%(n-1)+1,x=xr()%n,y=x,d=1;
 while(d==1){x=(mulmod(x,x,n)+c)%n;y=(mulmod(y,y,n)+c)%n;y=(mulmod(y,y,n)+c)%n;d=gcdu(x>y?x-y:y-x,n);}
 if(d!=n)return d;}}
static int nf; static u64 fq[64]; static int fv[64];
static void addf(u64 q){for(int i=0;i<nf;i++)if(fq[i]==q){fv[i]++;return;}fq[nf]=q;fv[nf]=1;nf++;}
static void fac_rec(u64 n){if(n==1)return;if(isprime(n)){addf(n);return;}
 for(u64 q=2;q<100&&q*q<=n;q++)if(n%q==0){fac_rec(q);fac_rec(n/q);return;}
 u64 d=rho(n);fac_rec(d);fac_rec(n/d);}
static void factor(u64 n){nf=0;for(u64 q=2;q<1000&&q*q<=n;q++)while(n%q==0){addf(q);n/=q;}fac_rec(n);}

static i64 inv_mod(i64 a,i64 m){i64 g=m,x=0,x1=1,a1=a%m;if(a1<0)a1+=m;i64 b=a1;while(b){i64 q=g/b,t=g-q*b;g=b;b=t;t=x-q*x1;x=x1;x1=t;}
 x%=m;if(x<0)x+=m;return x;}
/* witness test: -1 in R(N) mod e */
static unsigned char *bm; static int *lst; static int bmcap=0;
static int witness(u64 N,u64 e){
 if(e>(u64)bmcap){bmcap=e*2+16;bm=realloc(bm,bmcap);memset(bm,0,bmcap);lst=realloc(lst,sizeof(int)*bmcap);}
 factor(N); int n=0; lst[n++]=1%e; bm[1%e]=1; int hit=(1%e==e-1);
 for(int i=0;i<nf&&!hit;i++){u64 q=fq[i]%e,qi=inv_mod(q,e);int cur=n;
  for(int j=0;j<cur;j++){u64 r=lst[j],a=r,b=r;
   for(int k=0;k<fv[i];k++){a=a*q%e;b=b*qi%e;
    if(!bm[a]){bm[a]=1;lst[n++]=a;} if(!bm[b]){bm[b]=1;lst[n++]=b;}}}
  if(bm[e-1])hit=1;}
 if(bm[e-1])hit=1;
 for(int j=0;j<n;j++)bm[lst[j]]=0; return hit;}

static int jacobi(i64 a,i64 n){a%=n;if(a<0)a+=n;int t=1;while(a){while(a%2==0){a/=2;int r=n%8;if(r==3||r==5)t=-t;}
 i64 tmp=a;a=n;n=tmp;if(a%4==3&&n%4==3)t=-t;a%=n;}return n==1?t:0;}
static int allsplit(u64 p,u64 e){ /* every odd prime factor l of e has (p/l)=+1 */
 u64 m=e;for(u64 l=3;l*l<=m;l+=2){if(m%l==0){if(jacobi(p,l)!=1)return 0;while(m%l==0)m/=l;}}
 if(m>1&&jacobi(p,m)!=1)return 0;return 1;}

static u64 P;
static int omega(u64 m){int w=0;for(u64 l=2;l*l<=m;l++)if(m%l==0){w++;while(m%l==0)m/=l;}return w+(m>1);}
static int stratum_ok(u64 e,u64 f){ /* f a candidate control for e */
 if(f%8!=e%8)return 0; if(isprime(f)!=isprime(e))return 0; if(gcdu(f,P)!=1)return 0;
 if(jacobi(P,f)!=jacobi(P,e))return 0; if(allsplit(P,f)!=allsplit(P,e))return 0;
 if(gcdu(f,15015)!=gcdu(e,15015))return 0; if(omega(f)!=omega(e))return 0; return 1;}
static void test(const char*or,u64 e){
 if(e<3||e%4!=3||P%e==0)return;
 int h2=witness((P+e)/4,e),h1=witness((e*P+1)/4,e);
 /* control: 4 draws from the stratum (rejection sampling, includes e itself) */
 /* window symmetric about e (additive), half-width max(0.15 e, 24), clipped symmetrically at 3,
    so that a smooth e-dependence of the hit rate gives no first-order bias */
 u64 w=(u64)(0.15*e); if(w<24)w=24; if(e<3+w)w=e-3; u64 lo=e-w,hi=e+w; double c2=0,c1=0;int got=0,tries=0;
 while(got<4&&tries<20000){tries++;u64 f=lo+xr()%(hi-lo+1);f=f-(f%8)+(e%8);if(f<lo||f>hi||!stratum_ok(e,f))continue;
  c2+=witness((P+f)/4,f);c1+=witness((f*P+1)/4,f);got++;}
 if(got<4)return;
 printf("%s %llu %llu %d %d %.2f %.2f %d %d\n",or,P,e,h2,h1,c2/4,c1/4,jacobi(P,e),allsplit(P,e));}

#define MAXC 200000
static u64 cand[MAXC]; static int ncand;
#define SEENMAX 8000000
static unsigned char seenE[SEENMAX];
static void addc(u64 e){if(e<3||e%4!=3||e>=SEENMAX)return;if(seenE[e]||ncand>=MAXC)return;seenE[e]=1;cand[ncand++]=e;}
static void flush(const char*or,int maxc){ /* random subset of size maxc */
 for(int i=ncand-1;i>0;i--){int j=xr()%(i+1);u64 t=cand[i];cand[i]=cand[j];cand[j]=t;}
 for(int i=0;i<ncand;i++)seenE[cand[i]]=0;
 for(int i=0;i<ncand&&i<maxc;i++)test(or,cand[i]); ncand=0;}
static void adddiv(u64 v){ /* divisors = 3 mod 4 of v (v small) */
 for(u64 d=1;d*d<=v;d++)if(v%d==0){addc(d);addc(v/d);}}

/* CF of (P0+sqrt(D))/Q0, period collected; returns Q list in qs */
static u64 qs[2000000]; static int nq;
/* one full period of the Q's of the CF of (P0+sqrt(D))/Q0 (Q0 | D-P0^2), after a 2-step pre-period */
static void cf(i64 D,i64 P0,i64 Q0){ i64 s=(i64)sqrtl((long double)D); while(s*s>D)s--; while((s+1)*(s+1)<=D)s++;
 i64 Pk=P0,Qk=Q0; nq=0;
 for(int it=0;it<2;it++){ i64 a=(i64)floorl(((long double)Pk+sqrtl((long double)D))/Qk); i64 Pn=a*Qk-Pk,Qn=(D-Pn*Pn)/Qk; Pk=Pn;Qk=Qn; qs[nq++]=Qk<0?-Qk:Qk;}
 i64 Ps=Pk,Qs=Qk;
 for(int it=0;it<4000000;it++){ i64 a=(i64)floorl(((long double)Pk+sqrtl((long double)D))/Qk);
  i64 Pn=a*Qk-Pk, Qn=(D-Pn*Pn)/Qk; Pk=Pn;Qk=Qn; if(nq<2000000)qs[nq++]=Qk<0?-Qk:Qk;
  if(Pk==Ps&&Qk==Qs)break; } }
static void divs3(u64 s,u64*out,int*no){*no=0;for(u64 d=1;d*d<=s;d++)if(s%d==0){if(d%4==3)out[(*no)++]=d;if(d*d!=s&&(s/d)%4==3)out[(*no)++]=s/d;}}

int main(int argc,char**argv){int maxc=atoi(argv[1]);rng^=strtoull(argv[2],0,10)*0x9E3779B97F4A7C15ULL;int emaxp=atoi(argv[3]);
 u64 p; int onlyD=(argc>4&&argv[4][0]=='D'); if(argc>4&&!onlyD){while(scanf("%llu",&p)==1){P=p;u64 a=0,b=0;for(u64 e=3;!a||!b;e+=4){if(p%e==0)continue;if(!a&&witness((p+e)/4,e))a=e;if(!b&&witness((e*p+1)/4,e))b=e;}printf("%llu %llu %llu\n",p,a,b);}return 0;}
 while(scanf("%llu",&p)==1){P=p;
  /* A, A2 */
  if(!onlyD){cf(p,0,1); for(int i=0;i<nq;i++)addc(qs[i]); flush("A",maxc);
  for(int i=0;i<nq;i++)adddiv(qs[i]); flush("A2",maxc);
  /* divisor-source test on A-values: every a*d | Q, every e | a+d, e = 3 mod 4 */
  if(p<200000000ULL){ long tested=0,hits=0; static u64 seen[200000];int ns=0; u64 es[4096];int ne;
    for(int i=0;i<nq;i++){u64 Q=qs[i];int dup=0;for(int j=0;j<ns;j++)if(seen[j]==Q){dup=1;break;}if(dup)continue;if(ns<200000)seen[ns++]=Q;
     for(u64 a=1;a<=Q;a++)if(Q%a==0){u64 r=Q/a; for(u64 d=1;d<=r;d++)if(r%d==0){divs3(a+d,es,&ne);
       for(int t=0;t<ne;t++){u64 e=es[t];if(p%e==0)continue;tested++; u64 m=a*d; if(((p+e)/4)%m==0||((e*p+1)/4)%m==0)hits++;}}}}
    printf("DIV %llu %ld %ld\n",p,tested,hits);}
  /* B: sqrt(4p)/4 */
  cf(4*(i64)p,0,4); for(int i=0;i<nq;i++)addc(qs[i]); flush("B",maxc);
  /* C: (1+sqrt p)/2 */
  cf(p,1,2); for(int i=0;i<nq;i++)addc(qs[i]/2); flush("C",maxc);}
  /* D: negative Pell fundamental solution mod e: convergents of sqrt(p) over the (odd) period */
  { i64 s=(i64)sqrtl((long double)p); while(s*s>(i64)p)s--; while((s+1)*(s+1)<=(i64)p)s++;
    static i64 aq[4000000]; i64 Pk=0,Qk=1; int per=0; aq[0]=s;
    for(int k=1;k<4000000;k++){i64 Pn=aq[k-1]*Qk-Pk,Qn=((i64)p-Pn*Pn)/Qk;Pk=Pn;Qk=Qn;aq[k]=(s+Pk)/Qk;if(Qk==1){per=k;break;}}
    /* convergent index per-1 solves x^2 - p y^2 = (-1)^per; per is odd for p = 1 mod 4 prime */
    static unsigned char f1[200000],f2[200000],f3[200000];
    for(u64 e=3;e<=(u64)emaxp;e+=4){ f1[e]=f2[e]=f3[e]=0; if(p%e==0||per%2==0)continue; u64 x0=1,x1=aq[0]%e,y0=0,y1=1;
      for(int k=1;k<per;k++){u64 ak=aq[k]%e,xn=(ak*x1+x0)%e,yn=(ak*y1+y0)%e;x0=x1;x1=xn;y0=y1;y1=yn;}
      f1[e]=(x1==0); f2[e]=((x1+e-y1)%e==0||(x1+y1)%e==0); f3[e]=(x1==1||x1==e-1); }
    for(u64 e=3;e<=(u64)emaxp;e+=4)if(f1[e])addc(e); flush("D1",maxc);
    for(u64 e=3;e<=(u64)emaxp;e+=4)if(f2[e])addc(e); flush("D2",maxc);
    for(u64 e=3;e<=(u64)emaxp;e+=4)if(f3[e])addc(e); flush("D3",maxc);
    if(per%2==0)fprintf(stderr,"even period %llu\n",p); }
  /* F: Fermat */
  { u64 a=0,b=0; for(u64 bb=2;bb*bb<p;bb+=2){u64 r=p-bb*bb,s=(u64)sqrtl((long double)r);while(s*s>r)s--;while((s+1)*(s+1)<=r)s++;if(s*s==r){a=s;b=bb;break;}}
    u64 vals[4]={a,b,a+b,a>b?a-b:b-a}; for(int i=0;i<4;i++)adddiv(vals[i]); flush("F",maxc);}
  fflush(stdout);
 } return 0;}
