/* Brief 134: corrected main term M* at scale.
   For each input n (hard prime, or a square), for e = 3 mod 4 (e >= 3) up to EMAX, kinds II: N=(n+e)/4, I: N=(e n+1)/4
   (skipped if not an integer or gcd(N,e) > 1):
     S1_e  = #{d | N : d = -1 mod e}                         (a = 1 count)
     M_e   = (tau(N) - J_e(N)) / phi(e),  J_e = sum_{d|N} (d/e)  (Jacobi; = principal + (.|e) part; for prime e the real part)
     Sg_e  = #{(a,d) : a d | N, a + d = 0 mod e}             (general a; prime e only)
     Mg_e  = (sum_{n|N} tau(n) - sum_{n|N} tau(n)(n/e)) / (e-1)   (prime e only)
     Mfull = (2^omega(e)/phi(e)) #{d|N : -d is a QR mod every prime of e}  (all real characters; composite e only, for the square test)
   Output per n (tab separated):
     n  e1p Mfail1p  egp Mfailgp  e1a MfailJa  Mfullfail  then for T in Ts: S1p_T M_T   (prime e, cumulative)
   e1p = least prime e with S1>0 (-1 if none <= EMAX), Mfail1p = sum of M_e over prime e < e1p (largest M* with S = 0);
   egp, Mfailgp: same for the general-a count over prime e; e1a, MfailJa: over all e = 3 mod 4 (prime or composite), M by Jacobi;
   Mfullfail: like MfailJa but with Mfull for composite e. */
#include "common.h"
#include "rho.h"
static int jac(long long a,long long n){ a%=n; if(a<0)a+=n; int t=1; while(a){ while(a%2==0){a/=2; long long r=n%8; if(r==3||r==5)t=-t;} long long tmp=a;a=n;n=tmp; if(a%4==3&&n%4==3)t=-t; a%=n;} return n==1?t:0;}
#define EM 4000

static int *DL[EM]; static int G[EM];
static int isp_small(int n){ if(n<2)return 0; for(int d=2;d*d<=n;d++) if(n%d==0) return 0; return 1;}
static void mkdl(int e){ /* primitive root and dlog table */
  int phi=e-1; int fs[32],nf=0,m=phi; for(int d=2;d*d<=m;d++) if(m%d==0){fs[nf++]=d; while(m%d==0)m/=d;} if(m>1)fs[nf++]=m;
  for(int g=2;;g++){ int ok=1; for(int i=0;i<nf;i++) if(powmod(g,phi/fs[i],e)==1){ok=0;break;} if(ok){G[e]=g;break;} }
  DL[e]=calloc(e,sizeof(int)); u64 x=1; for(int k=0;k<phi;k++){ DL[e][x]=k; x=x*G[e]%e; } }
int main(int argc,char**argv){ int EMAX=atoi(argv[1]); sieve(3000000);
 int Ts[]={11,19,23,31,43,47,59,67,71,79,83,103}; int NT=12;
 for(int e=3;e<=EMAX;e+=4) if(isp_small(e)) mkdl(e);
 u64 n; u64 q[64]; int a[64]; static u64 res[1<<20]; static double H[EM], H2[EM];
 while(scanf("%llu",&n)==1){
  double M1=0,Mg=0,MJ=0,Mf=0, Scum=0; int e1p=-1,egp=-1,e1a=-1; double Mfail1p=0,Mfailgp=0,MfailJa=0,Mfullfail=0;
  double outS[12],outM[12]; int ti=0;
  for(int e=3;e<=EMAX;e+=4){
    int pe=isp_small(e);
    if(pe) while(ti<NT && Ts[ti]<e){outS[ti]=Scum;outM[ti]=M1;ti++;}
    if(e1p>0 && egp>0 && e1a>0 && e>103) break;
    double S1e=0,Me=0,Sge=0,Mge=0,Mfe=0; int any=0;
    /* phi(e) and prime factors of e */
    int ef[16],nef=0,m=e; double phi=e; for(int d=3;d*d<=m;d+=2) if(m%d==0){ef[nef++]=d; phi=phi/d*(d-1); while(m%d==0)m/=d;} if(m>1){ef[nef++]=m; phi=phi/m*(m-1);}
    for(int kind=0;kind<2;kind++){
      u64 N; if(kind==0){ if((n+e)%4) continue; N=(n+e)/4; } else { u128 t=(u128)e*n+1; if(t%4) continue; N=(u64)(t/4); }
      if(gcdu(N%e,e)!=1) continue; any=1;
      int k=factor2(N,q,a);
      double tau=1,J=1,tg=1,Jg=1; for(int i=0;i<k;i++){ tau*=a[i]+1; int l=jac(q[i]%e,e); double s=0,pw=1,sg=0,sgg=0; for(int j=0;j<=a[i];j++){s+=pw; sg+=(j+1)*pw; sgg+=(j+1); pw*=l;} J*=s; tg*=sgg; Jg*=sg; }
      Me+=(tau-J)/phi;
      /* a = 1 count by residue enumeration */
      int nr=1; res[0]=1%e; for(int i=0;i<k;i++){int n0=nr; u64 qq=q[i]%e,pw=1; for(int j=1;j<=a[i];j++){pw=pw*qq%e; for(int t=0;t<n0;t++) res[nr++]=res[t]*pw%e;}}
      int c=0,cf=0; for(int t=0;t<nr;t++){ if(res[t]==(u64)e-1)c++; if(!pe){ int ok=1; for(int z=0;z<nef;z++) if(jac((long long)(e-res[t]),ef[z])!=1){ok=0;break;} cf+=ok; } }
      S1e+=c; if(!pe) Mfe+= (double)(1<<nef)/phi*cf;
      if(pe){ /* general a: ratio d/a histogram in dlog space */
        int ph=e-1; for(int x=0;x<ph;x++)H[x]=0; H[0]=1;
        for(int i=0;i<k;i++){ int lq=DL[e][q[i]%e]; for(int x=0;x<ph;x++)H2[x]=0;
          for(int ii=0;ii<=a[i];ii++) for(int jj=0;ii+jj<=a[i];jj++){ int sh=(((jj-ii)*lq)%ph+ph)%ph; for(int x=0;x<ph;x++) if(H[x]!=0) H2[(x+sh)%ph]+=H[x]; }
          for(int x=0;x<ph;x++)H[x]=H2[x]; }
        Sge+=H[ph/2]; Mge+=(tg-Jg)/(e-1); }
    }
    if(!any) continue;
    if(pe){ if(e1p<0 && S1e>0){e1p=e; Mfail1p=M1;} if(egp<0 && Sge>0){egp=e; Mfailgp=Mg;} M1+=Me; Mg+=Mge; Scum+=S1e; }
    if(e1a<0 && S1e>0){ e1a=e; MfailJa=MJ; Mfullfail=Mf; }
    MJ+=Me; Mf+= pe? Me : Mfe;
  }
  while(ti<NT){outS[ti]=Scum;outM[ti]=M1;ti++;}
  printf("%llu\t%d\t%.4f\t%d\t%.4f\t%d\t%.4f\t%.4f",n,e1p,e1p<0?M1:Mfail1p,egp,egp<0?Mg:Mfailgp,e1a,e1a<0?MJ:MfailJa,e1a<0?Mf:Mfullfail);
  for(int i=0;i<NT;i++) printf("\t%.0f\t%.4f",outS[i],outM[i]); printf("\n"); fflush(stdout);
 }
}
