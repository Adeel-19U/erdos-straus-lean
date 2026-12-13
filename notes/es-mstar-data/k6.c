/* Brief 134: composite e up to EMAX (all e = 3 mod 4), a = 1, both kinds.  For each input p prints one line:
   p, then for each bucket B_j = [b_j, b_{j+1}) of e (b = 3,100,300,1000,3000,10000,30000,100000):
   S_B  MJ_B  Mfull_B  LB_B  MT_B (MJ restricted to divisors d >= e-1)  where S = #{d | N : d = -1 mod e}, MJ = (tau - J_e)/phi(e) (Jacobi), Mfull = all real chars,
   LB = 2/phi(e) summed over Jacobi-admissible e ((p/e) = -1, kind II only): the per-prime lower bound for MJ. */
#include "common.h"
#include "rho.h"
static int jac(long long a,long long n){ a%=n; if(a<0)a+=n; int t=1; while(a){ while(a%2==0){a/=2; long long r=n%8; if(r==3||r==5)t=-t;} long long tmp=a;a=n;n=tmp; if(a%4==3&&n%4==3)t=-t; a%=n;} return n==1?t:0;}
int main(int argc,char**argv){ int EMAX=atoi(argv[1]); sieve(3000000);
 long bs[]={3,100,300,1000,3000,10000,30000,100000,300000}; int NB=8;
 u64 n; u64 q[64]; int a[64]; static u64 res[1<<20], dv[1<<20];
 while(scanf("%llu",&n)==1){ double S[8]={0},MJ[8]={0},MF[8]={0},LB[8]={0},MT[8]={0};
  for(long e=3;e<=EMAX;e+=4){ int b=0; while(b<NB-1 && e>=bs[b+1]) b++;
    int ef[16],nef=0; long m=e; double phi=e; for(long d=3;d*d<=m;d+=2) if(m%d==0){ef[nef++]=d; phi=phi/d*(d-1); while(m%d==0)m/=d;} if(m>1){ef[nef++]=m; phi=phi/m*(m-1);}
    if(jac(n%e,e)==-1 && gcdu(n,e)==1) LB[b]+=2.0/phi;
    for(int kind=0;kind<2;kind++){
      u64 N; if(kind==0){ if((n+e)%4) continue; N=(n+e)/4; } else { u128 t=(u128)e*n+1; if(t%4) continue; N=(u64)(t/4); }
      if(gcdu(N%e,e)!=1) continue;
      int k=factor2(N,q,a); double tau=1,J=1;
      for(int i=0;i<k;i++){ tau*=a[i]+1; int l=jac(q[i]%e,e); double s=0,pw=1; for(int j=0;j<=a[i];j++){s+=pw;pw*=l;} J*=s; }
      MJ[b]+=(tau-J)/phi;
      int nr=1; res[0]=1%e; dv[0]=1; for(int i=0;i<k;i++){int n0=nr; u64 qq=q[i]%e,pw=1,pq=1; for(int j=1;j<=a[i];j++){pw=pw*qq%e; pq*=q[i]; for(int t=0;t<n0;t++){ dv[nr]=dv[t]*pq; res[nr++]=res[t]*pw%e;}}}
      int c=0,cf=0; for(int t=0;t<nr;t++){ if(res[t]==(u64)e-1)c++; int ok=1; for(int z=0;z<nef;z++) if(jac((long long)(e-res[t]),ef[z])!=1){ok=0;break;} cf+=ok; if(dv[t]>=(u64)e-1 && jac((long long)res[t],e)==-1) MT[b]+=2.0/phi; }
      S[b]+=c; MF[b]+=(double)(1<<nef)/phi*cf;
    } }
  printf("%llu",n); for(int b=0;b<NB;b++) printf("\t%.0f\t%.4f\t%.4f\t%.4f\t%.4f",S[b],MJ[b],MF[b],LB[b],MT[b]); printf("\n"); fflush(stdout); }
}
