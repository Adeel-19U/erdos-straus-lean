/* he_sim.c -- Brief 66: random-integer model for the a = 1 condition.  [heuristic model; Monte Carlo]
 *
 * Model of N_II(e) = (p+e)/4 and N_I(e) = (ep+1)/4 for a random hard prime p of size x:
 *  - primes q < Q0 = 30: v_q(N) drawn from the exact local law forced by p (p mod 840 in Mordell's six
 *    classes, uniform lifts mod q^k; p is a unit mod q):
 *      q | e          : v = 0 (N is coprime to e)
 *      q = 2          : v >= 1 surely and P(v >= j) = 2^(1-j) if e = 7 (mod 8); v = 0 if e = 3 (mod 8)
 *      q = 3, 5, 7    : P(v >= k) = [t in A_q] / (|A_q| q^(k-1)), t = -e (II) or -1/e (I) mod q,
 *                       A_3 = {1}, A_5 = {1,4}, A_7 = {1,2,4}
 *      q >= 11        : P(v >= k) = 1 / ((q-1) q^(k-1))
 *  - the Q0-rough part: a uniform random integer r in [1, Y], Y = X / (small part), conditioned to have
 *    no prime factor < Q0, generated with its factorisation by Kalai's algorithm (in log space above 10^12,
 *    where "s is prime" has probability 1/ln s and its residue mod e is a uniform unit; exact below);
 *  - N is conditioned on its forced residue mod e: N_I = 1/4 (mod e) always, N_II = p/4 with p a random
 *    hard residue mod e.  (This is the parity input of Brief 57: chi(N) is fixed for every character chi.)
 *  - N has an a = 1 condition at e iff some divisor of N is = -1 (mod e) (residues of all divisors).
 * X = x/4 (kind II) or e x/4 (kind I).  Output per e: P(no a=1 condition), kind II, kind I, product.
 * Usage: he_sim log10x EMAX M seed      (M samples per (e, kind))
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 rs; static inline u64 rnd(void){u64 z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline double unif(void){return ((rnd()>>11)+0.5)*(1.0/9007199254740992.0);}
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n); if(x==1||x==n-1)continue; int ok=0; for(int r=1;r<s;r++){x=mulmod(x,x,n); if(x==n-1){ok=1;break;}} if(!ok)return 0;}
  return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
#define Q0 30
static int sp[200], nsp=0;
/* a sampled N: list of (kind, value or hash, exponent).  kind 0: exact prime value; 1: virtual prime (hash) */
typedef struct{int virt; u64 v; int ex;} PF;
static PF F[256]; static int nF;
static const double LNT = 27.631021115928547; /* ln 1e12 */
/* Kalai: uniform r in (Y/10, Y] with no prime factor < Q0; appends its prime factors to F. lnY = ln Y */
static void rough_part(double lnY){
  for(;;){
    int n0=nF; double lsum=0; int bad=0;
    double L=lnY;
    while(L>LNT && !bad){ L+=log(unif()); if(L>LNT){ if(unif()<1.0/L){ F[nF].virt=1;F[nF].v=rnd();F[nF].ex=1;nF++; lsum+=L; } } }
    if(!bad){ double sd = L<LNT? exp(L): exp(LNT); u64 s=(u64)sd; if(lnY<=LNT) s=(u64)exp(lnY);
      while(s>1){ s=1+rnd()%s; if(s<2)break; if(isprime64(s)){ if(s<Q0){bad=1;break;}
          int f=-1; for(int i=n0;i<nF;i++) if(!F[i].virt&&F[i].v==s) f=i;
          if(f>=0)F[f].ex++; else {F[nF].virt=0;F[nF].v=s;F[nF].ex=1;nF++;} lsum+=log((double)s);} } }
    if(!bad && lsum<=lnY && unif()<exp(lsum-lnY)) return;
    nF=n0;
  }}
static u64 R[1<<16]; static u64 RES[256];
static u64 invmod(u64 a,u64 m){ long long t=0,nt=1,r=m,nr=a%m; while(nr){long long q=r/nr,x; x=t-q*nt;t=nt;nt=x; x=r-q*nr;r=nr;nr=x;} return (u64)(t<0?t+(long long)m:t);}
/* residues of the prime factors mod e; then force N = target (mod e) by resetting the residue of the
   largest prime factor q > e with exponent 1 (its residue is a uniform unit in the model, so this is
   exact conditioning).  Returns 0 if there is no such factor and N's residue is wrong (caller resamples). */
static int set_res(u64 e,u64 target){
  int j=-1; double big=0;
  for(int i=0;i<nF;i++){ u64 q;
    if(F[i].virt){ u64 h=F[i].v; do{ h=h*0x9E3779B97F4A7C15ULL+e*0xD1B54A32D192ED03ULL+1; h^=h>>29; q=(h>>11)%e; }while(gcdu(q,e)!=1); }
    else q=F[i].v%e;
    RES[i]=q; double sz = F[i].virt? 1e300 : (double)F[i].v;
    if(F[i].ex==1 && sz>(double)e && sz>=big){ if(!(sz==big && j>=0)){big=sz;j=i;} } }
  u64 r=1%e; for(int i=0;i<nF;i++) if(i!=j) for(int t=0;t<F[i].ex;t++) r=r*RES[i]%e;
  if(j<0) return r==target%e;
  RES[j]=target%e*invmod(r,e)%e; return 1;}
static int has_m1(u64 e){
  int c=1; R[0]=1%e;
  for(int i=0;i<nF;i++){ u64 q=RES[i];
    int c0=c; u64 pw=1; for(int t=1;t<=F[i].ex;t++){pw=pw*q%e; for(int j=0;j<c0;j++){u64 r=R[j]*pw%e; if(r==e-1)return 1; if(c<(1<<16))R[c++]=r;}}}
  return 0;}
/* residue of a random hard prime p mod e: uniform unit with p = 1 (3), p = +-1 (5), p in {1,2,4} (7) */
static u64 p_res(u64 e){ for(;;){ u64 u=rnd()%e; if(gcdu(u,e)!=1)continue;
    if(e%3==0 && u%3!=1)continue; if(e%5==0 && u%5!=1 && u%5!=4)continue; if(e%7==0 && !(u%7==1||u%7==2||u%7==4))continue; return u;}}
static int inA(int q,int t){ if(q==3)return t==1; if(q==5)return t==1||t==4; if(q==7)return t==1||t==2||t==4; return 1;}
static int Asz(int q){return q==3?1:q==5?2:q==7?3:1;}
/* sample N for kind T (2 = II, 1 = I), size lnX; returns into F */
static void sampleN(int T,u64 e,double lnX){
  nF=0; double ls=0;
  for(int i=0;i<nsp;i++){int q=sp[i]; if(e%q==0)continue; int v=0;
    if(q==2){ if(e%8==7){ v=1; while(unif()<0.5)v++; } }
    else{ double P1; if(q<=7){ int t; if(T==2) t=(int)((q-(e%q))%q); else { int ei=1; while((ei*(e%q))%q!=1)ei++; t=(q-ei)%q; }
          P1 = inA(q,t)? 1.0/Asz(q):0; } else P1=1.0/(q-1);
      double u=unif(); if(u<P1){ v=1; double P=P1/q; while(u<P){v++;P/=q;} } }
    if(v){F[nF].virt=0;F[nF].v=q;F[nF].ex=v;nF++; ls+=v*log((double)q);} }
  if(ls>lnX){ sampleN(T,e,lnX); return; } /* small part too big: resample */
  rough_part(lnX-ls);
}
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage: log10x EMAX M seed\n");return 1;}
  double lx=atof(argv[1])*log(10.0); int EMAX=atoi(argv[2]); long M=atol(argv[3]); rs=strtoull(argv[4],0,10);
  for(int q=2;q<Q0;q++){int ok=1;for(int d=2;d*d<=q;d++)if(q%d==0){ok=0;break;} if(ok)sp[nsp++]=q;}
  printf("# he_sim log10x=%s M=%ld: e\tfail_II\tfail_I\tfail_both(indep)\n",argv[1],M);
  for(u64 e=3;e<=(u64)EMAX;e+=4){ long fII=0,fI=0;
    u64 i4=invmod(4,e);
    for(long m=0;m<M;m++){
      u64 t2=p_res(e)*i4%e; do sampleN(2,e,lx-log(4.0)); while(!set_res(e,t2)); if(!has_m1(e))fII++;
      do sampleN(1,e,lx+log((double)e)-log(4.0)); while(!set_res(e,i4)); if(!has_m1(e))fI++; }
    double a=(double)fII/M,b=(double)fI/M; printf("%llu\t%.5f\t%.5f\t%.5f\n",e,a,b,a*b); fflush(stdout);}
  return 0;}
