/* zlists_all.c (Brief 59): every solution of (★) for τ ≤ T, from the complete box of zlists.c (notes/zlists.md §1).
 * Output: τ μ k a b c (a+τc) [1 if μ divides a+τc]. Usage: ./zlists_all T */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
int main(int argc,char**argv){int T=atoi(argv[1]);
for(ll t=1;t<=T;t++)
 for(ll mu=1;4*mu<=t+1+2*mu;mu++)
  for(ll k=1;4*mu*k<=t+1+2*mu;k++)
   for(ll x=1;4*mu*k*x<=t+1+2*mu;x++){
    ll g=4*mu*k*x-t-1; ll bN=g>0?(2*mu)/g:-1;
    for(int cs=0;cs<2;cs++){
     ll bmax=cs==0?mu*(1+2*x):mu*(1+x+x*t); if(bN>=0&&bN<bmax)bmax=bN;
     for(ll b=1;b<=bmax;b++){ll a,c;
      if(cs==0){ll D=4*mu*k*x*b-mu-t*b; if(D<=0)continue; ll n=mu*x+x*b; if(n%D)continue; a=x;c=n/D;}
      else {ll D=4*mu*k*x*b-mu-b; if(D<=0)continue; ll n=mu*x+t*b*x; if(n%D)continue; c=x;a=n/D; if(a==x) continue;}
      if(a<1||c<1)continue;
      if(cs==1 && a<c) continue; /* c=min, avoid dup when a<c handled by cs0 */
      if(cs==0 && a>c) continue;
      __int128 L=(__int128)4*mu*k*a*b*c, R=(__int128)mu*a+(__int128)mu*c+(__int128)a*b+(__int128)t*b*c;
      if(L!=R)continue;
      ll num=a+t*c; printf("%lld %lld %lld %lld %lld %lld %lld %d\n",t,mu,k,a,b,c,num, (int)(num%mu==0));
     }}}
}
