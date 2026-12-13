/* Brief 113: subset effect as a +-weighted product problem.
   For hard p and e = 3 mod 4 (3 <= e <= EMAX), kind T in {II, I}:
     N = (p+e)/4 (II) or (e p + 1)/4 (I); gcd(N,e)=1 always.
     R(N) = { prod q^j : |j| <= v_q(N) } mod e ; hit <=> -1 in R(N)
       <=> exist a,d with ad | N, a + d = 0 mod e (a witness with that e).
   For prime e also: Theorem Z (Kneser) certificate and Theorem B (Balandraud, safe primes).
   Output one line per (p,e,kind):
   p e kind jac Omega omega tau box Hsize hit zcert bcert nres
   Usage: zs EMAX < primes */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64; typedef __uint128_t u128;
static int pr[100000], npr;
static void sieve(int L){ char*c=calloc(L+1,1); for(int i=2;i<=L;i++) if(!c[i]){pr[npr++]=i; for(long j=(long)i*i;j<=L;j+=i)c[j]=1;} free(c);}

static u64 mm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 pm(u64 b,u64 e,u64 m){u64 r=1;b%=m;while(e){if(e&1)r=mm(r,b,m);b=mm(b,b,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 B[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%B[i]==0) return n==B[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 x=pm(B[i],d,n); if(x==1||x==n-1) continue; int ok=0; for(int r=1;r<s;r++){x=mm(x,x,n); if(x==n-1){ok=1;break;}} if(!ok) return 0;} return 1; }
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){ if(!(n&1)) return 2; for(u64 c=1;;c++){ u64 x=2,y=2,d=1; while(d==1){ x=(mm(x,x,n)+c)%n; y=(mm(y,y,n)+c)%n; y=(mm(y,y,n)+c)%n; d=gcdu(x>y?x-y:y-x,n);} if(d!=n) return d; } }
static int jacobi(long a,long n){ int r=1; a%=n; if(a<0)a+=n; while(a){ while(!(a&1)){a>>=1; long m=n&7; if(m==3||m==5) r=-r;} long t=a;a=n;n=t; if((a&3)==3&&(n&3)==3) r=-r; a%=n;} return n==1?r:0; }
static int isprime_small(int n){ if(n<2)return 0; for(int i=2;i*i<=n;i++) if(n%i==0) return 0; return 1;}
static long pw(long b,long x,long m){ long r=1; b%=m; while(x){ if(x&1) r=r*b%m; b=b*b%m; x>>=1;} return r;}
int main(int argc,char**argv){
  int EMAX=atoi(argv[1]); sieve(1100000);
  u64 p;
  while(scanf("%llu",&p)==1){
    for(int e=3;e<=EMAX;e+=4) for(int kind=2;kind>=1;kind--){
      u64 N = kind==2 ? (p+e)/4 : ((u64)e*p+1)/4;
      /* factor: trial division to 1000, then Miller-Rabin + Pollard rho */
      u64 q[64]; int k[64], nf=0; u64 n=N;
      for(int i=0;i<npr && pr[i]<1000;i++){ if(n%pr[i]==0){ q[nf]=pr[i];k[nf]=0; while(n%pr[i]==0){n/=pr[i];k[nf]++;} nf++; } }
      if(n>1){ u64 st[64]; int sp=0; st[sp++]=n;
        while(sp){ u64 x=st[--sp]; if(x==1) continue;
          if(isprime64(x)){ int f=-1; for(int i=0;i<nf;i++) if(q[i]==x) f=i; if(f<0){q[nf]=x;k[nf]=1;nf++;} else k[f]++; continue; }
          u64 d=rho(x); st[sp++]=d; st[sp++]=x/d; } }
      int Om=0; long tau=1, box=1; for(int i=0;i<nf;i++){Om+=k[i]; tau*=k[i]+1; box*=2*k[i]+1;}
      /* R(N) mod e as bitset */
      static char A[1024],B[1024]; memset(A,0,e); A[1]=1;
      static char H[1024]; memset(H,0,e); H[1]=1; /* subgroup generated */
      int nres=0;
      for(int i=0;i<nf;i++){
        long g=q[i]%e, gi=0; for(long x=1;x<e;x++) if(g*x%e==1){gi=x;break;}
        if(e>3||1){ int j=jacobi(g,e); if(j==-1) nres+=k[i]; }
        for(int t=0;t<k[i];t++){ memcpy(B,A,e); for(long x=0;x<e;x++) if(B[x]){ A[x*g%e]=1; A[x*gi%e]=1; } }
        /* closure for H */
        int ch=1; while(ch){ ch=0; for(long x=0;x<e;x++) if(H[x] && !H[x*g%e]){H[x*g%e]=1;ch=1;} }
      }
      int hit=A[e-1]; int Hs=0; for(int x=0;x<e;x++) Hs+=H[x];
      int jac=jacobi((long)(p%e),e);
      int zc=-1, bc=-1;
      if(isprime_small(e) && e>3){
        long m=(e-1)/2; zc=1;
        for(long d=1; d<=m; d++) if(m%d==0){
          long sum=0;
          for(int i=0;i<nf;i++){ long g=q[i]%e; int c; if(pw(g,d,e)==1) c=0; else if(pw(e-g,d,e)==1) c=1; else c=2; sum+= (long)c*k[i]; }
          if(sum < 2*m/d - 1){ zc=0; break; }
        }
        if(isprime_small((int)m)){ /* Balandraud on residue classes up to inversion, excluding 1 */
          char seen[1024]; memset(seen,0,e); int kk=0;
          for(int i=0;i<nf;i++){ long g=q[i]%e; if(g==1||jacobi(g,e)!=1) continue; long gi=pw(g,e-2,e); if(seen[g]||seen[gi]) continue; seen[g]=1; kk++; }
          bc = (nres>0) && ((long)kk*(kk+1)+1 >= m);
        }
      }
      if(zc==1 && !hit) fprintf(stderr,"Z VIOLATION p=%llu e=%d\n",p,e);
      if(bc==1 && !hit) fprintf(stderr,"B VIOLATION p=%llu e=%d\n",p,e);
      printf("%llu %d %d %d %d %d %ld %ld %d %d %d %d %d\n",p,e,kind,jac,Om,nf,tau,box,Hs,hit,zc,bc,nres);
    }
  }
  return 0;
}
