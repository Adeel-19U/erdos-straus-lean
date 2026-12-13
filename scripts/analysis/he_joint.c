/* he_joint.c -- Brief 66: joint random model for e1 (least e with an a = 1 condition).  [heuristic model]
 *
 * One sample = one "random hard prime p of size x", represented by its residue profile:
 *   p mod 2^20 (p = 1 mod 8), p mod 3^k (p = 1 mod 3), p mod 5^k (p = +-1), p mod 7^k (p in {1,2,4}),
 *   p mod q^k for the other primes q < QS = 200 (a uniform unit), p mod q for primes QS <= q <= EMAX.
 * For each e = 3, 7, 11, ... and each kind T, N = (p+e)/4 (II) or (ep+1)/4 (I) is modelled as
 *   N = S * r,  S = the QS-smooth part, read off exactly from the profile (v_q(N) exact up to the stored
 *   precision, geometric beyond it), r = a random QS-rough integer in [1, X/S] (Kalai's algorithm; above
 *   10^6 in log space with "prime" probability 1/ln s), X = x/4 resp. e x/4.
 *   The residues of r's prime factors mod e are uniform units, except that the largest one is set so that
 *   N = (p mod e)/4 (II) resp. 1/4 (I) mod e: the residue of N is forced by p (Brief 57's parity input).
 *   If r = 1 and S has the wrong residue, r is resampled (this slightly under-weights QS-smooth N; after
 *   1000 tries, which happens only when S nearly fills X, the residue is not forced).
 * Event at e: some divisor of N is = -1 (mod e), for either kind.  Samples are independent across e
 * given the profile; all correlations between different e come from the shared profile.
 * Deep tails: multilevel splitting.  When fewer than M/4 samples survive (no condition yet), each
 * survivor is cloned (same profile, fresh future) and its weight divided; this is unbiased.
 * Output: E, S(E) = P(e1 > E) (weighted estimate), alive samples, and the hazard at E.
 * Usage: he_joint log10x EMAX M seed     (M < 0: marginal mode, |M| fresh profiles per e, no splitting;
 *        optional 5th argument st: only every st-th e = 3 + 4 st k)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 rs; static inline u64 rnd(void){u64 z=(rs+=0x9E3779B97F4A7C15ULL);z=(z^(z>>30))*0xBF58476D1CE4E5B9ULL;z=(z^(z>>27))*0x94D049BB133111EBULL;return z^(z>>31);}
static inline double unif(void){return ((rnd()>>11)+0.5)*(1.0/9007199254740992.0);}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 invmod(u64 a,u64 m){ long long t=0,nt=1,r=m,nr=a%m; while(nr){long long q=r/nr,x; x=t-q*nt;t=nt;nt=x; x=r-q*nr;r=nr;nr=x;} return (u64)(t<0?t+(long long)m:t);}
#define QS 200
#define SIEVE 1000000
static unsigned char *isp; static int primes[200000], np=0, nqs=0; /* primes < QS are primes[0..nqs) */
static u64 qpow[64]; /* stored modulus q^K for q < QS */
static int EMAX, NPE; /* number of primes <= EMAX */
typedef struct { u64 *m; double w; } Prof;   /* m[i] = p mod qpow[i] (i < nqs), p mod primes[i] (i >= nqs) */
static int allowed(int q,u64 r){ if(q==2) return r%8==1; if(q==3) return r%3==1; if(q==5) return r%5==1||r%5==4; if(q==7) return r%7==1||r%7==2||r%7==4; return r%q!=0; }
static void new_prof(Prof*P){ for(int i=0;i<NPE;i++){ u64 M = i<nqs? qpow[i] : (u64)primes[i]; u64 r; do r=rnd()%M; while(!allowed(primes[i],r)); P->m[i]=r; } P->w=1; }
/* p mod e via CRT */
static u64 p_mod(Prof*P,u64 e){ u64 r=0,M=1; u64 ee=e;
  for(int i=0;i<NPE && ee>1;i++){ u64 q=primes[i]; if(ee%q) continue; u64 qk=1; while(ee%q==0){ee/=q;qk*=q;}
    u64 a=P->m[i]%qk; /* combine r mod M with a mod qk */
    u64 t=( (a+qk-(r%qk)) %qk ) * invmod(M%qk,qk) % qk; r=r+M*t; M*=qk; }
  return r%e; }
/* valuation v_q(N) for q = primes[i] < QS from the profile; geometric continuation beyond precision */
static int val(Prof*P,int i,int T,u64 e){ u64 q=primes[i], M=qpow[i], pm=P->m[i]; u128 X;
  if(e%q==0) return 0;
  X = T==2 ? (u128)pm + e : (u128)e*pm + 1;  /* X = 4N mod M (as an integer representative) */
  if(q==2){ int v=0; u64 y=(u64)(X%M); if(y==0){ v=20; while(unif()<0.5)v++; } else while(!(y&1)){y>>=1;v++;} return v-2; }
  u64 y=(u64)(X%M); if(y==0){ int v=0; u64 t=M; while(t>1){t/=q;v++;} while(unif()<1.0/q)v++; return v; }
  int v=0; while(y%q==0){y/=q;v++;} return v; }
typedef struct{int virt; u64 v; int ex; double lsz;} PF;
static PF F[512]; static int nF; static u64 RES[512];
static const double LNS = 13.815510557964274; /* ln 1e6 */
static void rough(double lnY){
  for(;;){ int n0=nF; double lsum=0; int bad=0; double L=lnY;
    while(L>LNS){ L+=log(unif()); if(L>LNS && unif()<1.0/L){ F[nF].virt=1;F[nF].v=rnd();F[nF].ex=1;F[nF].lsz=L;nF++; lsum+=L; } }
    u64 s=(u64)exp(L<lnY?L:lnY); if(s>SIEVE)s=SIEVE;
    while(s>1){ s=1+rnd()%s; if(s<2)break; if(isp[s]){ if(s<QS){bad=1;break;}
        int f=-1; for(int i=n0;i<nF;i++) if(!F[i].virt&&F[i].v==s) f=i;
        if(f>=0)F[f].ex++; else {F[nF].virt=0;F[nF].v=s;F[nF].ex=1;F[nF].lsz=log((double)s);nF++;} lsum+=log((double)s);} }
    if(!bad && lsum<=lnY && unif()<exp(lsum-lnY)) return;
    nF=n0; }}
static u64 Rr[1<<16];
/* one kind at one e: 1 if N has a divisor = -1 (mod e) */
static int trial(Prof*P,int T,u64 e,double lx){
  u64 pe=p_mod(P,e), i4=invmod(4,e); u64 target = T==2 ? pe*i4%e : i4;
  double lnX = lx + (T==1? log((double)e):0) - log(4.0);
  int ns=0; double ls=0; nF=0;
  for(int i=0;i<nqs;i++){ int v=val(P,i,T,e); if(v>0){ F[nF].virt=0;F[nF].v=primes[i];F[nF].ex=v;F[nF].lsz=log((double)primes[i]);nF++; ls+=v*log((double)primes[i]); } }
  ns=nF; u64 sres=1%e; for(int i=0;i<ns;i++){ RES[i]=F[i].v%e; for(int t=0;t<F[i].ex;t++) sres=sres*RES[i]%e; }
  double lnY = lnX-ls; if(lnY<0) lnY=0;
  for(int att=0;;att++){ nF=ns; rough(lnY);
    int j=-1; double big=-1; for(int i=ns;i<nF;i++){ if(F[i].ex==1 && F[i].lsz>big){big=F[i].lsz;j=i;} }
    u64 r=sres; for(int i=ns;i<nF;i++){ u64 q; if(F[i].virt){ u64 h=F[i].v; do{ h=h*0x9E3779B97F4A7C15ULL+e*0xD1B54A32D192ED03ULL+1; h^=h>>29; q=(h>>11)%e; }while(gcdu(q,e)!=1); } else q=F[i].v%e; RES[i]=q; if(i!=j) for(int t=0;t<F[i].ex;t++) r=r*q%e; }
    if(j<0){ if(r==target || att>=1000) break; else continue; } /* att cap: S alone nearly fills X (rare) */
    RES[j]=target*invmod(r,e)%e; break; }
  int c=1; Rr[0]=1%e;
  for(int i=0;i<nF;i++){ u64 q=RES[i]; int c0=c; u64 pw=1; for(int t=1;t<=F[i].ex;t++){pw=pw*q%e; for(int k=0;k<c0;k++){u64 x=Rr[k]*pw%e; if(x==e-1)return 1; if(c<(1<<16))Rr[c++]=x;}}}
  return 0; }
int main(int argc,char**argv){
  if(argc<5){fprintf(stderr,"usage: log10x EMAX M seed\n");return 1;}
  double lx=atof(argv[1])*log(10.0); EMAX=atoi(argv[2]); long M=atol(argv[3]); rs=strtoull(argv[4],0,10);
  isp=malloc(SIEVE+1); memset(isp,1,SIEVE+1); isp[0]=isp[1]=0; for(long i=2;i*i<=SIEVE;i++) if(isp[i]) for(long j=i*i;j<=SIEVE;j+=i) isp[j]=0;
  for(int i=2;i<=SIEVE;i++) if(isp[i]) primes[np++]=i;
  while(primes[nqs]<QS) nqs++;
  for(int i=0;i<nqs;i++){ u64 q=primes[i], m=1; if(q==2) m=1ULL<<20; else while(m*q < (1ULL<<40)) m*=q; qpow[i]=m; }
  NPE=0; while(NPE<np && primes[NPE]<=EMAX) NPE++; if(NPE<nqs) NPE=nqs;
  if(M<0){ /* marginal mode: |M| fresh profiles per e; prints e, fail_II, fail_I, fail_both */
    M=-M; Prof P; P.m=malloc(sizeof(u64)*NPE);
    printf("# he_joint marginal mode log10x=%s M=%ld\n# e\tfail_II\tfail_I\tfail_both\n",argv[1],M);
    long st = argc>5? atol(argv[5]) : 1; /* optional: every st-th e only */
    for(u64 e=3;e<=(u64)EMAX;e+=4*st){ long a=0,b=0,c=0;
      for(long i=0;i<M;i++){ new_prof(&P); int x2=trial(&P,2,e,lx), x1=trial(&P,1,e,lx); if(!x2)a++; if(!x1)b++; if(!x1&&!x2)c++; }
      printf("%llu\t%.5f\t%.5f\t%.5f\n",e,(double)a/M,(double)b/M,(double)c/M); fflush(stdout); }
    return 0; }
  long cap=8*M; Prof*A=malloc(sizeof(Prof)*cap), *B=malloc(sizeof(Prof)*cap); u64*pool=malloc(sizeof(u64)*NPE*cap*2); u64*pool2=pool+(size_t)NPE*cap;
  for(long i=0;i<cap;i++){A[i].m=pool+(size_t)i*NPE; B[i].m=pool2+(size_t)i*NPE;}
  long n=M; for(long i=0;i<n;i++) new_prof(&A[i]);
  printf("# he_joint log10x=%s EMAX=%d M=%ld seed=%s\n# E\tS(E)=P(e1>E)\talive\thazard\n",argv[1],EMAX,M,argv[2+2]);
  for(u64 e=3;e<=(u64)EMAX;e+=4){
    double win=0,wout=0; long m=0;
    for(long i=0;i<n;i++){ win+=A[i].w; int ok = trial(&A[i],2,e,lx) || trial(&A[i],1,e,lx);
      if(!ok){ wout+=A[i].w; Prof t=B[m]; B[m]=A[i]; A[i]=t; m++; } }
    Prof*t=A; A=B; B=t; n=m;
    printf("%llu\t%.4e\t%ld\t%.4f\n",e,wout/M,n,win>0?wout/win:NAN); fflush(stdout);
    if(n==0) break;
    if(n<M/4){ long R=(M+n-1)/n; long k=0; /* clone into B then swap */
      for(long i=0;i<n;i++) for(long r=0;r<R;r++){ memcpy(B[k].m,A[i].m,sizeof(u64)*NPE); B[k].w=A[i].w/R; k++; }
      t=A;A=B;B=t; n=k; }
  }
  return 0; }
