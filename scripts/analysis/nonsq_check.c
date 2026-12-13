/* nonsq_check.c (Brief 64): independent check of a hits file "tau a c Z":
 * Z | a+tau*c, Z an odd prime power l^t with l ∤ tau, some d | a+c with Z ≡ -d (mod 4ac); builds (mu,k,a,b,c)
 * and checks (★) 4mu k abc = mu a + mu c + ab + tau bc exactly (128-bit). Also checks every non-square tau <= T occurs.
 * Usage: ./nonsq_check T < hits */
#include <stdio.h>
#include <stdlib.h>
typedef long long ll; typedef __int128 i128;
int main(int argc,char**argv){ll T=atoll(argv[1]); char*seen=calloc(T+1,1); ll t,a,c,Z,n=0;
 while(scanf("%lld %lld %lld %lld",&t,&a,&c,&Z)==4){
  ll N=a+t*c; if(N%Z){printf("FAIL div %lld\n",t);return 1;}
  if(Z%2==0){printf("FAIL even %lld\n",t);return 1;}
  ll l=0,z=Z; for(ll p=3;p*p<=z;p+=2) if(z%p==0){l=p;break;} if(!l) l=z; while(z%l==0) z/=l;
  if(z!=1){printf("FAIL not prime power %lld %lld\n",t,Z);return 1;} if(t%l==0){printf("FAIL l|tau %lld\n",t);return 1;}
  ll q=4*a*c,d,found=0; for(d=1;d<=a+c;d++) if((a+c)%d==0 && (Z+d)%q==0){found=1;break;}
  if(!found){printf("FAIL class %lld\n",t);return 1;}
  ll mu=N/Z,k=(Z+d)/q,b=(a+c)/d; i128 L=(i128)4*mu*k*a*b*c, R=(i128)mu*a+(i128)mu*c+(i128)a*b+(i128)t*b*c;
  if(L!=R){printf("FAIL star %lld\n",t);return 1;}
  if(t>=1&&t<=T) seen[t]=1; n++;}
 ll miss=0; for(ll s=1;s<=T;s++){ll r=1; while(r*r<s)r++; if(r*r==s){if(seen[s]){printf("FAIL square %lld\n",s);return 1;} continue;} if(!seen[s]){miss++; if(miss<=10)printf("missing %lld\n",s);}}
 printf("checked %lld hits; non-squares missing: %lld\n",n,miss); return 0;}
