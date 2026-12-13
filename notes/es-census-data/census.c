/* Brief 137: census of all solutions of 4/p = 1/x+1/y+1/z for hard primes p.
   Parametrisation (derived in es-census.md §1; Elsholtz-Tao §2):
     Type II: (x,y,z) = (abd, acdp, bcdp), 4abcd = cp + a + b, e = (a+b)/c, 4abd = p + e.
     Type I : (x,y,z) = (abdp, acd, bcd), 4abcd = c + (a+b)p, e = (a+b)/c, 4abd = ep + 1.
   Canonical labels: a <= b (y <= z), gcd(a,b,c) = 1 (unique, §1).
   Modes:
     full  EB      : complete Type II (e-sieve e<=EB + (a,d)-case) and complete Type I (cases A,B,C); p < 1e9.
     big   EB EI   : complete Type II; Type I complete only for e <= EI.
   Common args: DUMPE (dump solutions with e <= DUMPE to stdout lines 'S p type a b c d e'), EM (main-term cut-off).
   Output per prime: 'P p mode fII fI ...' (see print below) and 'M p kind e W MR MJ' cumulative lines. */
#include "common.h"
#include "rho.h"
typedef struct{unsigned char t; u64 a,b,c,d,e;} sol;
static sol *S; static long nS, capS;
static void add(int t,u64 a,u64 b,u64 c,u64 d,u64 e){ if(nS==capS){capS=capS?2*capS:1024;S=realloc(S,capS*sizeof(sol));} S[nS++]=(sol){t,a,b,c,d,e}; }
static u64 g3(u64 a,u64 b,u64 c){return gcdu(gcdu(a,b),c);}
static int ndiv; static u64 *DV; static int capDV;
static void divisors(u64*q,int*al,int k){ int n=1; for(int i=0;i<k;i++) n*= (al[i]+1); if(n>capDV){capDV=n;DV=realloc(DV,sizeof(u64)*n);} DV[0]=1; ndiv=1;
 for(int i=0;i<k;i++){int n0=ndiv;u64 pw=1;for(int j=1;j<=al[i];j++){pw*=q[i];for(int t=0;t<n0;t++)DV[ndiv++]=DV[t]*pw;}} }
static int cmpu(const void*x,const void*y){u64 a=*(u64*)x,b=*(u64*)y;return a<b?-1:a>b;}
/* pairs a<=b, ab|N, e|a+b, gcd(a,b,(a+b)/e)=1 -> record type t (d = N/(ab)) */
static long pairs_rec(int t,u64 N,u64 e,u64 p,u64*q,int*al,int k){
 divisors(q,al,k); qsort(DV,ndiv,sizeof(u64),cmpu); long cnt=0;
 for(int i=0;i<ndiv;i++){u64 a=DV[i]; if((u128)a*a>N)break; u64 M=N/a; u64 r=(e-a%e)%e;
  if(M<e){ u64 b=r; if(b>=a && b>0 && M%b==0){u64 c=(a+b)/e; if(g3(a,b,c)==1 && (t==2 || b%p)){add(t,a,b,c,M/b,e);cnt++;}} continue;}
  for(int j=i;j<ndiv;j++){u64 b=DV[j]; if(b>M)break; if(b%e!=r)continue; if(M%b)continue; u64 c=(a+b)/e; if(g3(a,b,c)==1 && (t==2||b%p)){add(t,a,b,c,M/b,e);cnt++;}}}
 return cnt;}
/* W = #ordered (a,b), ab|N, a+b == 0 mod e (no gcd condition); uses DV (sorted) */
static long Wcount(u64 N,u64 e){ long w=0; for(int i=0;i<ndiv;i++){u64 a=DV[i];u64 M=N/a;u64 r=(e-a%e)%e; for(int j=0;j<ndiv;j++){u64 b=DV[j]; if(b>M)break; if(b%e==r && M%b==0) w++;}} return w;}
static int jac(long long a,long long n){ /* Jacobi (a/n), n odd>0 */ a%=n; if(a<0)a+=n; int r=1; while(a){ while(a%2==0){a/=2; long long m=n%8; if(m==3||m==5)r=-r;} long long t=a;a=n;n=t; if(a%4==3&&n%4==3)r=-r; a%=n;} return n==1?r:0;}
/* main terms for N (factored q,al,k) at e: MR (all real characters), MJ (principal + Jacobi) */
static void mainterms(u64*q,int*al,int k,u64 e,double*MR,double*MJ){
 u64 ep[16];int ne=0; u64 x=e; double phi=e; for(u64 r=3;r*r<=x;r+=2) if(x%r==0){ep[ne++]=r;phi*=1-1.0/r;while(x%r==0)x/=r;} if(x>1){ep[ne++]=x;phi*=1-1.0/x;}
 /* restrict to the e-free part N' of N (as in Brief 131) */
 u64 q2[64];int al2[64];int k2=0; for(int j=0;j<k;j++) if(e%q[j]){q2[k2]=q[j];al2[k2]=al[j];k2++;} q=q2;al=al2;k=k2;
 double tot=0; for(int S_=0;S_<(1<<ne);S_++){ int chim1=1; for(int i=0;i<ne;i++) if(S_>>i&1){ if(ep[i]%4==3) chim1=-chim1; }
  double prod=1; for(int j=0;j<k;j++){ int ch=1; for(int i=0;i<ne;i++) if(S_>>i&1) ch*=jac((long long)(q[j]%ep[i]),(long long)ep[i]); double s=0,pw=1; for(int t=0;t<=al[j];t++){s+=(t+1)*pw;pw*=ch;} prod*=s;}
  tot+=chim1*prod;}
 *MR=tot/phi;
 double A=1,B=1; for(int j=0;j<k;j++){ int ch=jac((long long)(q[j]%e),(long long)e); double s=0,s2=0,pw=1; for(int t=0;t<=al[j];t++){s+=(t+1);s2+=(t+1)*pw;pw*=ch;} A*=s;B*=s2;}
 *MJ=(A-B)/phi; }
static u64 isqrt64(u64 n){u64 r=(u64)sqrtl((long double)n); while(r*r>n)r--; while((r+1)*(r+1)<=n)r++; return r;}
/* ---------- Type II complete ---------- */
static int EMc; static double cumW[2][64],cumR[2][64],cumJ[2][64]; static u64 cut[64]; static int ncut;
static void mt_record(int kind,u64 N,u64 e,u64*q,int*al,int k){ /* kind 0 = II, 1 = I; needs DV sorted for N */
 if(e>(u64)EMc) return; double R,J; mainterms(q,al,k,e,&R,&J); long w=Wcount(N,e);
 for(int c=0;c<ncut;c++) if(e<=cut[c]){cumW[kind][c]+=w;cumR[kind][c]+=R;cumJ[kind][c]+=J;} }
static int MTONLY;
static void typeII(u64 p,u64 EB){
 u64 T=p/EB+2; u64 I=(EB-3)/4+1; u64 N0=(p+3)/4; u64 NM=N0+I; u64 lim=isqrt64(NM)+1;
 /* segmented factorisation of consecutive integers N0..N0+I-1 */
 const u64 BL=1<<15; u64 *rem=malloc(BL*8); u64 (*fq)[24]=malloc(BL*sizeof(*fq)); int (*fa)[24]=malloc(BL*sizeof(*fa)); int *fk=malloc(BL*sizeof(int));
 for(u64 s=0;s<I;s+=BL){ u64 L=(I-s<BL)?I-s:BL; for(u64 i=0;i<L;i++){rem[i]=N0+s+i;fk[i]=0;}
  for(int t=0;t<NPR && (u64)PR[t]<=lim;t++){u64 l=PR[t]; u64 st=(l-(N0+s)%l)%l; for(u64 i=st;i<L;i+=l){int c=0;while(rem[i]%l==0){rem[i]/=l;c++;} fq[i][fk[i]]=l;fa[i][fk[i]]=c;fk[i]++;}}
  for(u64 i=0;i<L;i++){ if(rem[i]>1){fq[i][fk[i]]=rem[i];fa[i][fk[i]]=1;fk[i]++;}
   u64 N=N0+s+i, e=3+4*(s+i); if(p%e==0 && e>1) continue; /* e = p: N divisible by p, skip (no hard p hits; see notes) */
   pairs_rec(2,N,e,p,fq[i],fa[i],fk[i]); mt_record(0,N,e,fq[i],fa[i],fk[i]); } }
 free(rem);free(fq);free(fa);free(fk);
 /* (a,d)-case: ad <= T, accept only e > EB */
 u64 q[64];int al[64]; if(MTONLY) return;
 for(u64 a=1;a<=T;a++) for(u64 d=1;a*d<=T;d++){ if(4*a*a*d>3*p) break; u64 P=p+4*a*a*d,u=4*a*d; int k=factor2(P,q,al); divisors(q,al,k);
   for(int i=0;i<ndiv;i++){u64 D=DV[i]; if(D%u!=u-1) continue; u64 e=P/D; if(e<=EB||e%p==0) continue; u64 c=(D+1)/u; u128 bb=((u128)c*p+a); if(bb%D){fprintf(stderr,"bdiv fail\n");exit(1);} u64 b=(u64)(bb/D);
    if(b<a) continue; if(g3(a,b,c)!=1) continue; if(e*c!=a+b){fprintf(stderr,"e fail\n");exit(1);} add(2,a,b,c,d,e);} }
}
/* ---------- Type I for e <= EI (exact in that range) ---------- */
static void typeI_small(u64 p,u64 EI){ u64 q[64];int al[64];
 for(u64 e=3;e<=EI;e+=4){ u64 N=(e*p+1)/4; int k=factor2(N,q,al); pairs_rec(1,N,e,p,q,al,k); mt_record(1,N,e,q,al,k);} }
/* ---------- Type I complete (p < 1e9) ---------- */
static void typeI_full(u64 p){ u64 Ym=2*p/3; u64 L=(u64)pow((double)Ym,2.0/3.0)+2; while((u128)L*L*L<(u128)Ym*Ym) L++;
 u64 q[64];int al[64];
 /* A: ad <= L */
 for(u64 a=1;a<=L;a++) for(u64 d=1;a*d<=L;d++){ u64 Q=4*a*a*d+1,u=4*a*d; int k=factor2(Q,q,al); divisors(q,al,k);
   for(int i=0;i<ndiv;i++){u64 e=DV[i],m=Q/e; if((m+p)%u) continue; u64 c=(m+p)/u; if(c*e<=a) continue; u64 b=c*e-a; if(b<a||b%p==0||g3(a,b,c)!=1) continue;
    if((u128)4*a*b*c*d!=(u128)c+(u128)(a+b)*p){fprintf(stderr,"A id fail\n");exit(1);} add(1,a,b,c,d,e);} }
 /* B: ac <= L, ad > L */
 for(u64 a=1;a<=L;a++) for(u64 c=1;a*c<=L;c++){ if(c>=p) break; u64 R=a*p+c,u=4*a*c; int k=factor2(R,q,al); divisors(q,al,k);
   for(int i=0;i<ndiv;i++){u64 m=DV[i]; if((m+p)%u) continue; u64 d=(m+p)/u; if(a*d<=L) continue; u64 b=R/m; if(b<a||(a+b)%c||b%p==0||g3(a,b,c)!=1) continue; u64 e=(a+b)/c;
    if((u128)4*a*b*c*d!=(u128)c+(u128)(a+b)*p){fprintf(stderr,"B id fail\n");exit(1);} add(1,a,b,c,d,e);} }
 /* C: cd <= L, ad > L, ac > L */
 for(u64 c=1;c<=L;c++) for(u64 d=1;c*d<=L;d++){ u64 Q=p*p+4*c*c*d,u=4*c*d; int k=factor2(Q,q,al); divisors(q,al,k);
   for(int i=0;i<ndiv;i++){u64 m=DV[i]; if((u128)m*m>Q) continue; if((m+p)%u) continue; u64 m2=Q/m; if((m2+p)%u) continue; u64 a=(m+p)/u,b=(m2+p)/u;
    if(a*d<=L||a*c<=L) continue; if((a+b)%c||b%p==0||g3(a,b,c)!=1) continue; u64 e=(a+b)/c;
    if((u128)4*a*b*c*d!=(u128)c+(u128)(a+b)*p){fprintf(stderr,"C id fail\n");exit(1);} add(1,a,b,c,d,e);} }
}
static int isprm(u64 e){return isprime64(e);}
int main(int argc,char**argv){
 if(argc<5){fprintf(stderr,"usage: census full|big EB EI DUMPE EM < primes\n");return 1;}
 int full=!strcmp(argv[1],"full"); MTONLY=!strcmp(argv[1],"mt"); u64 EB=strtoull(argv[2],0,10),EI=strtoull(argv[3],0,10),DUMPE=strtoull(argv[4],0,10); EMc=atoi(argv[5]);
 u64 cuts[]={11,19,43,103,499,1999,9999}; ncut=0; for(int i=0;i<7;i++) if(cuts[i]<=(u64)EMc) cut[ncut++]=cuts[i];
 sieve(2000000); u64 p;
 while(scanf("%llu",&p)==1){ nS=0; memset(cumW,0,sizeof cumW);memset(cumR,0,sizeof cumR);memset(cumJ,0,sizeof cumJ);
  u64 eb=EB; if(eb>2*p) eb=2*p+3;
  typeII(p,eb); typeI_small(p,EI); long nIsmall=0; for(long i=0;i<nS;i++) if(S[i].t==1) nIsmall++;
  if(full){ long keep=0; for(long i=0;i<nS;i++) if(S[i].t==2) S[keep++]=S[i]; nS=keep; typeI_full(p);
   long n1=0; for(long i=0;i<nS;i++) if(S[i].t==1 && S[i].e<=EI) n1++; if(n1!=nIsmall){fprintf(stderr,"MISMATCH typeI small-e p=%llu %ld vs %ld\n",p,n1,nIsmall);} }
  /* sanity: canonical labels unique */
  long c[2][2][2]={{{0}}}; u64 emin[3]={~0ULL,~0ULL,~0ULL}, ea1[3]={~0ULL,~0ULL,~0ULL}; long nII=0,nI=0,nIle=0;
  for(long i=0;i<nS;i++){sol s=S[i]; int t=s.t==2?1:0; if(t)nII++; else {nI++; if(s.e<=EI)nIle++;}
   c[t][s.a==1][isprm(s.e)]++; if(s.e<emin[t])emin[t]=s.e; if(s.a==1&&s.e<ea1[t])ea1[t]=s.e;
   if(s.e<=DUMPE) printf("S %llu %d %llu %llu %llu %llu %llu\n",p,s.t,s.a,s.b,s.c,s.d,s.e);}
  /* P p full fII fI fI(e<=EI) | counts [type][a==1][eprime] | emin_I emin_II ea1_I ea1_II */
  printf("P %llu %d %ld %ld %ld | %ld %ld %ld %ld %ld %ld %ld %ld | %lld %lld %lld %lld\n",p,full,nII,nI,nIle,
   c[0][0][0],c[0][0][1],c[0][1][0],c[0][1][1],c[1][0][0],c[1][0][1],c[1][1][0],c[1][1][1],
   (long long)emin[0],(long long)emin[1],(long long)ea1[0],(long long)ea1[1]);
  for(int k=0;k<2;k++) for(int ci=0;ci<ncut;ci++) printf("M %llu %s %llu %.0f %.4f %.4f\n",p,k?"I":"II",cut[ci],cumW[k][ci],cumR[k][ci],cumJ[k][ci]);
  fflush(stdout); }
 return 0; }
