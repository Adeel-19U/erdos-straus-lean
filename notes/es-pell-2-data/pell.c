// Brief 120: per-prime existence objects (CF of sqrt p, Pell, Fermat) as witness sources.
// Usage: pell <mode> [file]   mode=range: all hard primes < LIM ; mode=file: primes from file (one per line)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef __uint128_t u128;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1%m;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int mr(u64 n){if(n<2)return 0;static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u64 x=powm(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){if(n%2==0)return 2;for(u64 c=1;;c++){u64 x=2,y=2,d=1;
 while(d==1){x=(mulm(x,x,n)+c)%n;y=(mulm(y,y,n)+c)%n;y=(mulm(y,y,n)+c)%n;d=gcdu(x>y?x-y:y-x,n);}if(d!=n)return d;}}
static int smallp[200];static int nsp=0;
static int fac(u64 n,u64*q,int*k){int m=0;
 for(int i=0;i<nsp&&n>1;i++){u64 p=smallp[i];if(n%p==0){int c=0;while(n%p==0){n/=p;c++;}q[m]=p;k[m]=c;m++;}}
 u64 st[64];int sp=0;if(n>1)st[sp++]=n;
 while(sp){u64 x=st[--sp];if(mr(x)){int f=-1;for(int i=0;i<m;i++)if(q[i]==x)f=i;if(f>=0)k[f]++;else{q[m]=x;k[m]=1;m++;}continue;}
  u64 d=rho(x);st[sp++]=d;st[sp++]=x/d;}
 return m;}
// -1 in R(N) mod e, restricted to prime factors with mask
static int witR(u64*q,int*k,int m,int e,int usemask,const char*mask){
 static char S[256],T[256];memset(S,0,e);S[1%e]=1;
 for(int i=0;i<m;i++){ if(usemask&&!mask[i])continue; int g=q[i]%e,gi=0;for(int t=1;t<e;t++)if(g*t%e==1){gi=t;break;}
  for(int r=0;r<k[i];r++){memset(T,0,e);for(int s=0;s<e;s++)if(S[s]){T[s]=1;T[s*g%e]=1;T[s*gi%e]=1;}memcpy(S,T,e);} }
 return S[e-1];}
static int jac(long a,long n){int r=1;a%=n;if(a<0)a+=n;while(a){while(!(a&1)){a>>=1;long t=n&7;if(t==3||t==5)r=-r;}long t=a;a=n;n=t;if((a&3)==3&&(n&3)==3)r=-r;a%=n;}return n==1?r:0;}
#define NE 50
int EV[NE]; static char ISP[2000000]; static char prevq[2000000]; static u64 prevqb=0;
static const int FE[11]={11,19,23,31,43,47,59,67,71,79,83};
int main(int argc,char**argv){
 for(int i=2;nsp<200;i++){int pr=1;for(int j=2;j*j<=i;j++)if(i%j==0){pr=0;break;}if(pr)smallp[nsp++]=i;}
 for(int i=0;i<NE;i++)EV[i]=3+4*i;
 for(int i=2;i<2000000;i++)ISP[i]=1; for(int i=2;i*i<2000000;i++)if(ISP[i])for(int j=i*i;j<2000000;j+=i)ISP[j]=0;
 u64 M=1;for(int i=0;i<11;i++)M*=FE[i];
 // read primes
 u64*P=malloc(sizeof(u64)*400000);int np=0;
 if(!strcmp(argv[1],"range")){u64 L=strtoull(argv[2],0,10);char*s=calloc(L,1);
  for(u64 i=2;i*i<L;i++)if(!s[i])for(u64 j=i*i;j<L;j+=i)s[j]=1;
  for(u64 n=2;n<L;n++)if(!s[n]){int r=n%840;if(r==1||r==121||r==169||r==289||r==361||r==529)P[np++]=n;}free(s);}
 else{FILE*f=fopen(argv[2],"r");u64 x;while(fscanf(f,"%llu",&x)==1)P[np++]=x;fclose(f);}
 fprintf(stderr,"np=%d\n",np);
 // output per p: p, period, bc8, then per e (50): W_II W_I cfsel(e|Q) cfeq(e==Q) cfhalfsel ; W from CF-primes (II,I) ; then for FE: pell x/y mod e, fermat a/b mod e
 printf("# p per bc8 | per-e: e:WII,WI,div,eq,divhalf,cfII,cfI,ctlII,ctlI | pell f | fermat f\n");
 // need Q-prime sets per p for control: store compact small-prime bitsets of primes dividing some Q_k (Q_k<2sqrt p)
 int rank=argc>3?atoi(argv[3]):0, nr=argc>4?atoi(argv[4]):1; int first=1;
 for(int ip=0;ip<np;ip++){ if(ip%nr!=rank)continue; u64 p=P[ip];u64 a0=(u64)sqrtl((long double)p);while(a0*a0>p)a0--;while((a0+1)*(a0+1)<=p)a0++;
  // CF of sqrt p
  static char div[NE],eq[NE],divh[NE];memset(div,0,NE);memset(eq,0,NE);memset(divh,0,NE);
  u64 Pk=0,Qk=1,ak=a0; u64 h1=1,h2=0,k1=0,k2=1; // convergents mod M: h_{-1}=1,h_{-2}=0 ; k_{-1}=0,k_{-2}=1
  u64 hm=a0%M,hm1=1,km=1,km1=0; long per=0;
  // Q-prime set: collect via mark array of primes up to 2sqrt(p)+2
  static char *qmark=0; static u64 qcap=0; u64 qb=2*a0+4; if(qb>qcap){qmark=realloc(qmark,qb);qcap=qb;} memset(qmark,0,qb);
  u64 xr=hm,yr=km;
  while(1){ u64 Pn=ak*Qk-Pk; u64 Qn=(p-Pn*Pn)/Qk; u64 an=(a0+Pn)/Qn; Pk=Pn;Qk=Qn;ak=an;per++;
   if(Qk<qb)qmark[Qk]=1;
   if(Qk==1&&per>0){ xr=hm;yr=km; break;} // period ends when Q=1; convergent before is (hm,km) -> (x,y) with x^2-p y^2 = (-1)^per
   u64 hn=(mulm(ak%M,hm,M)+hm1)%M, kn=(mulm(ak%M,km,M)+km1)%M; hm1=hm;hm=hn;km1=km;km=kn;}
  for(int i=0;i<NE;i++){ for(u64 m=EV[i]; m<qb; m+=EV[i]) if(qmark[m]){div[i]=1;break;} if((u64)EV[i]<qb && qmark[EV[i]]) eq[i]=1; }
  static char *hmark=0; static u64 hcap=0; if(qb>hcap){hmark=realloc(hmark,qb);hcap=qb;} memset(hmark,0,qb);
  // CF of sqrt(4p)/4 = (0+sqrt D)/Q with D=4p, Q=4
  { u64 D=4*p; u64 sD=2*a0; while(sD*sD>D)sD--; while((sD+1)*(sD+1)<=D)sD++; long long Pq=0,Qq=4; long long sd=sD; long long aq=(Pq+sd)/Qq;
    for(long it=0;it<4*per+10;it++){ long long Pn=aq*Qq-Pq; long long Qn=((long long)D-Pn*Pn)/Qq; Pq=Pn;Qq=Qn; aq=(Pq+sd)/Qq;
      long long aQ=Qq<0?-Qq:Qq; if((u64)aQ<qb) hmark[aQ]=1; else for(int i=0;i<NE;i++) if(aQ%EV[i]==0)divh[i]=1; } 
    for(int i=0;i<NE;i++) for(u64 m=EV[i]; m<qb; m+=EV[i]) if(hmark[m]){divh[i]=1;break;} }
  // Q-prime mark: primes dividing some Q value
  // build list of distinct prime factors of Q values: mark primes q s.t. exists marked multiple
  static char *qpr=0; static u64 qpc=0; if(qb>qpc){qpr=realloc(qpr,qb);qpc=qb;} memset(qpr,0,qb);
  for(u64 q=2;q<qb;q++){ if(!ISP[q])continue; for(u64 m=q;m<qb;m+=q) if(qmark[m]){qpr[q]=1;break;} }
  // bc8
  int bc8 = powm(p-4,(p-1)/8,p)==1;
  printf("%llu %ld %d",p,per,bc8);
  for(int i=0;i<NE;i++){int e=EV[i]; int W[2],cf[2],ct[2];
   for(int T=0;T<2;T++){ u64 N= T==0? (p+e)/4 : ((u64)e*p+1)/4; u64 q[64];int k[64];int m=fac(N,q,k);
     W[T]=witR(q,k,m,e,0,0); char mask[64]; for(int j=0;j<m;j++) mask[j]= (q[j]<qb && qpr[q[j]]);
     cf[T]=witR(q,k,m,e,1,mask);
     for(int j=0;j<m;j++) mask[j]= (q[j]<prevqb && prevq[q[j]]); ct[T]= !first ? witR(q,k,m,e,1,mask) : 0; }
   printf(" %d:%d%d%d%d%d%d%d%d%d",e,W[0],W[1],div[i],eq[i],divh[i],cf[0],cf[1],ct[0],ct[1]);}
  // verify pell/fermat mod e done in python; save Q-prime set as control for next prime
  if(ip<np-1){ /* control for next prime must come from a different, independent prime: use this one */ }
  // pell: x^2 - p y^2 = -1 iff per odd
  printf(" |");
  for(int i=0;i<11;i++){int e=FE[i]; long x=xr%e,y=yr%e; int f; if(y==0)f=e; else {long yi=0;for(int t=1;t<e;t++)if(y*t%e==1){yi=t;break;} f=x*yi%e;} printf(" %d",f);}
  // fermat
  printf(" |");
  { u64 c=2; while(powm(c,(p-1)/2,p)!=p-1)c++; u64 t=powm(c,(p-1)/4,p); if(t>p/2)t=p-t; u64 r0=p,r1=t; while(r1*r1>p){u64 r2=r0%r1;r0=r1;r1=r2;} u64 A=r1,B=(u64)sqrtl((long double)(p-A*A)); while(B*B>p-A*A)B--; while((B+1)*(B+1)<=p-A*A)B++;
    if(A*A+B*B!=p){fprintf(stderr,"fermat fail %llu\n",p);} if(A%2==0){u64 s=A;A=B;B=s;}
    for(int i=0;i<11;i++){int e=FE[i]; long a=A%e,b=B%e; int f; if(b==0)f=e; else{long bi=0;for(int t2=1;t2<e;t2++)if(b*t2%e==1){bi=t2;break;} f=a*bi%e; if(f>e-f)f=e-f;} printf(" %d",f);} }
  memcpy(prevq,qpr,qb); prevqb=qb; first=0;
  printf(" | %llu %llu\n", xr%M, yr%M); if(0)(stderr,"even period %llu\n",p);
 }
 return 0;}
