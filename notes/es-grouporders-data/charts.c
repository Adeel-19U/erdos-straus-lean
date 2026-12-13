/* Brief 124: group-order charts m*p+1 (m=1..12) for hard primes and a control.
   For X = m p + 1 the readings that factor X (paper derivation in notes/es-grouporders.md §1):
     IIlin : X has a divisor f == -1 (mod 4m)              [Type II, c=m, a=1]
     Ilin  : X has a divisor g == -p (mod 4m)              [Type I,  a=m, c=1]
     IIquad: m = 4Kc^2 and X has a divisor f == -1 (mod 4Kc) [Type II via 4Kc^2 p+1=(4aKc-1)(4dKc-1)]
     Idir  : m == 3 mod 4 and C(I, m, a) for some a        [Type I at e=m]
   Output per prime: p hard(0/1) mask(bits m-1 = chart m fires) rmask(4 bits per m: readings)
   usage: charts range LO HI CTRLSTEP   (hard primes in [LO,HI), plus every CTRLSTEP-th prime==1 mod 24 not hard)
          charts list < primes.txt                                                                       */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){if(n<2)return 0;static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u64 x=powm(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){if(n%2==0)return 2;for(u64 c=1;;c++){u64 y=2,x,g=1,q=1,ys=0;u64 m=64,r=1;
 do{x=y;for(u64 i=0;i<r;i++)y=(mulm(y,y,n)+c)%n;u64 k=0;do{ys=y;for(u64 i=0;i<m&&i<r-k;i++){y=(mulm(y,y,n)+c)%n;q=mulm(q,x>y?x-y:y-x,n);}g=gcdu(q,n);k+=m;}while(k<r&&g==1);r<<=1;}while(g==1);
 if(g==n){do{ys=(mulm(ys,ys,n)+c)%n;g=gcdu(x>ys?x-ys:ys-x,n);}while(g==1);}if(g!=n)return g;}}
static int SP[2000],nsp;
static int fac(u64 n,u64*P,int*E){int k=0;for(int i=0;i<nsp&&(u64)SP[i]*SP[i]<=n;i++){u64 q=SP[i];if(n%q==0){int e=0;while(n%q==0){n/=q;e++;}P[k]=q;E[k]=e;k++;}}
 if(n==1)return k;u64 st[64];int ns=0;st[ns++]=n;
 while(ns){u64 x=st[--ns];if(x==1)continue;if(isprime(x)){int j;for(j=0;j<k;j++)if(P[j]==x){E[j]++;break;}if(j==k){P[k]=x;E[k]=1;k++;}continue;}u64 d=rho(x);st[ns++]=d;st[ns++]=x/d;}
 return k;}
static int divs(u64 n,u64*D){u64 P[64];int E[64];int k=fac(n,P,E);int c=1;D[0]=1;for(int i=0;i<k;i++){int c0=c;u64 pp=1;for(int e=1;e<=E[i];e++){pp*=P[i];for(int j=0;j<c0;j++)D[c++]=D[j]*pp;}}return c;}
static u64 Dv[1<<16],Dw[1<<16];
static int chart(u64 p,int m,int*rm){u64 X=(u64)m*p+1;int nd=divs(X,Dv);int r=0;u64 M=4*(u64)m;
 u64 negp=(M-p%M)%M;
 for(int i=0;i<nd;i++){if(Dv[i]%M==M-1)r|=1; if(Dv[i]%M==negp)r|=2;}
 if(m%4==0){int q=m/4; for(int c=1;c*c<=q;c++) if(q%(c*c)==0){u64 K=q/(c*c),Mo=4*K*c; for(int i=0;i<nd;i++) if(Dv[i]%Mo==Mo-1){r|=4;break;}}}
 if(m%4==3){u64 N=X/4;int nn=divs(N,Dw);for(int i=0;i<nn&&!(r&8);i++){u64 a=Dw[i],Na=N/a;for(int j=0;j<nn;j++){u64 d=Dw[j];if(Na%d==0&&(a+d)%m==0){r|=8;break;}}}}
 *rm=r;return r!=0;}
static int ishard(u64 p){int c=p%840;return c==1||c==121||c==169||c==289||c==361||c==529;}
static void doprime(u64 p,int hard){int mask=0;u64 rmask=0;for(int m=1;m<=12;m++){int rm;if(chart(p,m,&rm))mask|=1<<(m-1);rmask|=(u64)rm<<(4*(m-1));}
 printf("%llu %d %d %llx\n",(unsigned long long)p,hard,mask,(unsigned long long)rmask);}
int main(int argc,char**argv){
 {char s[20000];memset(s,1,sizeof s);for(int i=2;i<20000;i++)if(s[i]){if(nsp<2000)SP[nsp++]=i;for(int j=2*i;j<20000;j+=i)s[j]=0;}}
 if(argc>1&&!strcmp(argv[1],"list")){unsigned long long p;while(scanf("%llu",&p)==1)doprime(p,ishard(p));return 0;}
 u64 lo=strtoull(argv[2],0,10),hi=strtoull(argv[3],0,10);int cs=atoi(argv[4]);
 u64 S=1<<22;u64 rt=(u64)sqrt((double)hi)+2;char*small=calloc(rt+1,1);int*pr=malloc(sizeof(int)*(rt+1));int npr=0;
 for(u64 i=2;i<=rt;i++)if(!small[i]){pr[npr++]=i;for(u64 j=i*i;j<=rt;j+=i)small[j]=1;}
 char*seg=malloc(S);long cc=0;
 for(u64 L=lo;L<hi;L+=S){u64 R=L+S<hi?L+S:hi;memset(seg,1,R-L);
  for(int i=0;i<npr;i++){u64 q=pr[i];if(q*q>=R)break;u64 st=(L+q-1)/q*q;if(st<q*q)st=q*q;for(u64 j=st;j<R;j+=q)seg[j-L]=0;}
  for(u64 x=L;x<R;x++){if(!seg[x-L]||x<2)continue;if(x%24!=1)continue;if(ishard(x))doprime(x,1);else if(cs>0&&(cc++%cs)==0)doprime(x,0);}}
 return 0;}
