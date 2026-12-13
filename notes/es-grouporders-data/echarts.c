/* Brief 124 §2d comparison: the 12 ordinary charts "witness at e" (C(II,e,a) or C(I,e,a), any a), e = 3,7,...,47.
   Reads p, prints p mask (bit i = chart e=3+4i fires). Uses charts.c's factoring.                                 */
#include <stdio.h>
#include <stdint.h>
typedef uint64_t u64; typedef unsigned __int128 u128;
static u64 mulm(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powm(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulm(r,a,m);a=mulm(a,a,m);e>>=1;}return r;}
static int isprime(u64 n){if(n<2)return 0;static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u64 x=powm(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulm(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){if(n%2==0)return 2;for(u64 c=1;;c++){u64 y=2,x,g=1,q=1,ys=0,m=64,r=1;
 do{x=y;for(u64 i=0;i<r;i++)y=(mulm(y,y,n)+c)%n;u64 k=0;do{ys=y;for(u64 i=0;i<m&&i<r-k;i++){y=(mulm(y,y,n)+c)%n;q=mulm(q,x>y?x-y:y-x,n);}g=gcdu(q,n);k+=m;}while(k<r&&g==1);r<<=1;}while(g==1);
 if(g==n){do{ys=(mulm(ys,ys,n)+c)%n;g=gcdu(x>ys?x-ys:ys-x,n);}while(g==1);}if(g!=n)return g;}}
static int fac(u64 n,u64*P,int*E){int k=0;for(u64 q=2;q<1000&&q*q<=n;q++){if(n%q==0){int e=0;while(n%q==0){n/=q;e++;}P[k]=q;E[k]=e;k++;}}
 if(n==1)return k;u64 st[64];int ns=0;st[ns++]=n;while(ns){u64 x=st[--ns];if(x==1)continue;if(isprime(x)){int j;for(j=0;j<k;j++)if(P[j]==x){E[j]++;break;}if(j==k){P[k]=x;E[k]=1;k++;}continue;}u64 d=rho(x);st[ns++]=d;st[ns++]=x/d;}return k;}
static u64 D[1<<16];
static int wit(u64 X,u64 e){if(X%4)return 0;u64 N=X/4;u64 P[64];int E[64];int k=fac(N,P,E);int c=1;D[0]=1;
 for(int i=0;i<k;i++){int c0=c;u64 pp=1;for(int j=1;j<=E[i];j++){pp*=P[i];for(int l=0;l<c0;l++)D[c++]=D[l]*pp;}}
 for(int i=0;i<c;i++){u64 a=D[i],Na=N/a;for(int j=0;j<c;j++){u64 d=D[j];if(Na%d==0&&(a+d)%e==0)return 1;}}return 0;}
int main(){unsigned long long p;while(scanf("%llu",&p)==1){int m=0;for(int i=0;i<12;i++){u64 e=3+4*i;if(wit(p+e,e)||wit(e*p+1,e))m|=1<<i;}printf("%llu %d\n",p,m);}return 0;}
