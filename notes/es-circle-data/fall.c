/* Brief 119: all solutions of 4/n = 1/x+1/y+1/z, x<=y<=z, for n on stdin (n <= 4e5).
   Prints n, total, primitive Type I, primitive Type II, other
   (Type I: n divides exactly one of x,y,z and is coprime to the other two; Type II: n divides two, coprime to the third). */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int spf[400001];
static u64 gcd(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 g128(u128 a,u64 b){ return gcd(b, (u64)(a % b)); }
int P[64],K[64],np;
static void addf(u64 m,int mult){ while(m>1){int p=spf[m];int k=0;while(m%p==0){m/=p;k++;} int i; for(i=0;i<np;i++) if(P[i]==p) break; if(i==np){P[np]=p;K[np]=0;np++;} K[i]+=k*mult;} }
long tot,t1,t2,oth; u64 gA,gB,gx; long gn;
static void classify(u64 x,u64 y,u128 z){ u64 n=gn; int dx=(x%n==0),dy=(y%n==0),dz=(z%n==0); int c=dx+dy+dz;
  int cx = gcd(x,n)==1, cy=gcd(y,n)==1, cz=g128(z,n)==1;
  tot++; if(c==1 && ((dx&&cy&&cz)||(dy&&cx&&cz)||(dz&&cx&&cy))) t1++; else if(c==2 && ((!dx&&cx)||(!dy&&cy)||(!dz&&cz))) t2++; else oth++; }
static void rec(int i,u64 u){ if(u>gB) return; if(i==np){ if((u+gB)%gA==0){ u128 B2=(u128)gB*gB; u128 v=B2/u; if(u<=v && (u128)u+gB >= (u128)gA*gx){ u64 y=(u+gB)/gA; u128 z=(v+gB)/gA; if(y>=gx) classify(gx,y,z);} } return; }
  u64 pw=1; for(int k=0;k<=2*K[i];k++){ if(u*pw>gB) break; rec(i+1,u*pw); if(pw> gB/P[i]) break; pw*=P[i]; } }
int main(){ for(int i=2;i<=400000;i++) if(!spf[i]) for(int j=i;j<=400000;j+=i) if(!spf[j]) spf[j]=i;
  long n; while(scanf("%ld",&n)==1){ tot=t1=t2=oth=0; gn=n;
    for(u64 x=n/4+1; x<= (u64)(3*n)/4; x++){ u64 A=4*x-n, B=(u64)n*x; u64 g=gcd(A,B); A/=g; B/=g;
      np=0; addf(n,1); addf(x,1); /* remove g */ { u64 m=g; while(m>1){ int p; /* g divides n*x; factor g by trial over P */ for(int i=0;i<np;i++){ p=P[i]; while(m%p==0){m/=p; K[i]--;} } break; } }
      int j=0; for(int i=0;i<np;i++) if(K[i]>0){P[j]=P[i];K[j]=K[i];j++;} np=j;
      gA=A; gB=B; gx=x; rec(0,1); }
    printf("%ld\t%ld\t%ld\t%ld\t%ld\n",n,tot,t1,t2,oth); fflush(stdout); }
}
