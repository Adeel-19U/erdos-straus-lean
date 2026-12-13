/* Brief 124 §4: objects of Q(sqrt(-p)) as witness sources. For each hard p (stdin), disc D = -4p:
   h = h(-4p) by counting reduced forms; for every admissible e < 200 (e = 3 mod 4 prime, (p/e) = -1, so e splits in
   Q(sqrt(-p))) the class of the prime form above e: its order, and its 2-power part relative to the least admissible e0.
   Witness at e: C(II,e,a) or C(I,e,a) for some a. Output: p h e1 | e ord wit wII wI rel  (rel = u mod 8 up to sign,
   [e]^hodd = [e0]^(u hodd), 0 if t < 3)                                                                      */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef long long ll; typedef __int128 LL;
static int *spf; static ll SPFN;
static int PR[20000],npr;
static int divs(ll n,ll*D){ll P[40];int E[40],k=0;
 for(int i=0;n>SPFN&&i<npr&&(ll)PR[i]*PR[i]<=n;i++){ll q=PR[i];if(n%q==0){int e=0;while(n%q==0){n/=q;e++;}P[k]=q;E[k]=e;k++;}}
 if(n>SPFN){P[k]=n;E[k]=1;k++;n=1;}
 while(n>1){ll q=spf[n];int e=0;while(n%q==0){n/=q;e++;}P[k]=q;E[k]=e;k++;}
 int c=1;D[0]=1;for(int i=0;i<k;i++){int c0=c;ll pp=1;for(int e=1;e<=E[i];e++){pp*=P[i];for(int j=0;j<c0;j++)D[c++]=D[j]*pp;}}return c;}
typedef struct{ll a,b,c;}F; static ll Dd;
static ll gcdl(ll a,ll b){if(a<0)a=-a;if(b<0)b=-b;while(b){ll t=a%b;a=b;b=t;}return a;}
static void xgcd(ll a,ll b,ll*g,ll*x,ll*y){ll x0=1,y0=0,x1=0,y1=1;while(b){ll q=a/b,t;t=a-q*b;a=b;b=t;t=x0-q*x1;x0=x1;x1=t;t=y0-q*y1;y0=y1;y1=t;}*g=a;*x=x0;*y=y0;}
static ll fdiv(ll a,ll b){ll q=a/b; if((a%b!=0)&&((a<0)!=(b<0)))q--; return q;}
static ll mod(ll a,ll m){ll r=a%m; return r<0?r+m:r;}
static F norm(F f){ll k=fdiv(f.a-f.b,2*f.a); f.b+=2*k*f.a; f.c=(ll)(((LL)f.b*f.b-Dd)/(4*f.a)); return f;}
static F red(F f){f=norm(f); while(f.a>f.c){F g={f.c,-f.b,f.a}; f=norm(g);} if(f.a==f.c&&f.b<0)f.b=-f.b; return f;}
static F comp(F f1,F f2){ if(f1.a>f2.a){F t=f1;f1=f2;f2=t;}
 ll a1=f1.a,b1=f1.b,a2=f2.a,b2=f2.b,c2=f2.c; ll s=(b1+b2)/2, n=b2-s, y1,d,u,v,x2,y2,d1;
 if(a2%a1==0){y1=0;d=a1;} else {xgcd(a2,a1,&d,&u,&v); y1=u;}
 if(s%d==0){y2=-1;x2=0;d1=d;} else {xgcd(s,d,&d1,&u,&v); x2=u; y2=-v;}
 ll v1=a1/d1, v2=a2/d1; ll r=(ll)mod((ll)(((LL)y1*y2%v1*n - (LL)x2*c2)%v1),v1);
 ll b3=b2+2*v2*r, a3=v1*v2; ll c3=(ll)(((LL)c2*d1+(LL)r*(b2+v2*r))/v1);
 F g={a3,b3,c3}; (void)c3; g.c=(ll)(((LL)b3*b3-Dd)/(4*a3)); return red(g);}
static F fpow(F f,ll k){F r={1,0,-Dd/4};while(k){if(k&1)r=comp(r,f);f=comp(f,f);k>>=1;}return r;}
static int isid(F f){return f.a==1;}
static int isprimeS(ll n){if(n<2)return 0;for(ll q=2;q*q<=n;q++)if(n%q==0)return 0;return 1;}
static ll powm(ll a,ll e,ll m){ll r=1;a%=m;while(e){if(e&1)r=r*a%m;a=a*a%m;e>>=1;}return r;}
static ll DV[1<<14],DW[1<<14];
static int witness(ll X,int e){ if(X%4)return 0; ll N=X/4; int n=divs(N,DV); for(int i=0;i<n;i++){ll a=DV[i],Na=N/a; for(int j=0;j<n;j++){ll d=DV[j]; if(Na%d==0&&(a+d)%e==0)return 1;}} return 0;}
static ll order(F f,ll h){ll P[32];int k=0;ll x=h;for(ll q=2;q*q<=x;q++)if(x%q==0){P[k++]=q;while(x%q==0)x/=q;}if(x>1)P[k++]=x;
 ll o=h;for(int i=0;i<k;i++){while(o%P[i]==0&&isid(fpow(f,o/P[i])))o/=P[i];}return o;}
int main(int argc,char**argv){SPFN=atoll(argv[1]);spf=calloc(SPFN+1,sizeof(int));for(ll i=2;i<=SPFN;i++)if(!spf[i])for(ll j=i;j<=SPFN;j+=i)if(!spf[j])spf[j]=i; for(ll i=2;i<=SPFN&&npr<20000;i++) if(spf[i]==i) PR[npr++]=i;
 ll p; while(scanf("%lld",&p)==1){ Dd=-4*p; ll h=0;
  for(ll b=0;3*b*b<=4*p;b+=2){ll ac=(b*b+4*p)/4; int n=divs(ac,DW); for(int i=0;i<n;i++){ll a=DW[i],c=ac/a; if(a<b||a>c||a==0)continue; if(b==0||a==b||a==c)h+=1; else h+=2;}}
  int e1=0; for(int e=3;e<4000;e+=4){ if(witness(p+e,e)||witness((ll)e*p+1,e)){e1=e;break;} }
  ll t=0,ho=h;while(ho%2==0){ho/=2;t++;}
  printf("%lld %lld %d |",p,h,e1); F x0; int have0=0; ll m2=1LL<<t;
  for(int e=3;e<200;e+=4){ if(!isprimeS(e)||powm(p%e,(e-1)/2,e)!=e-1) continue;
   ll be=0; while((be*be+p)%e) be++; F f={e,2*be,(be*be+p)/e}; f=red(f); ll o=order(f,h);
   int wII=witness(p+e,e), wI=witness((ll)e*p+1,e); int rel=0; F x=fpow(f,ho);
   if(!have0){x0=x;have0=1;rel=1;} else if(t>=3){ /* find u odd with x = x0^u */ F y=x0; for(ll u=1;u<m2;u+=2){ if(u>1) y=comp(y,comp(x0,x0)); if(y.a==x.a&&y.b==x.b){ll uu=u%8; rel=(uu==1||uu==7)?1:2;break;} if(y.a==x.a&&y.b==-x.b){} } }
   printf(" %d:%lld:%d:%d:%d:%d",e,o,wII|wI,wII,wI,rel);}
  printf("\n");}
 return 0;}
