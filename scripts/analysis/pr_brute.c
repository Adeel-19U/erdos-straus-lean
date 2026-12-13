/* pr_brute.c -- brute-force check for pr_split2 (notes/p-residues.md §6.1).  [computed]
 * Lists every witness class (a,b,e) with gcd(a,b)=1 and ab <= X containing eta(tau;T) (T may contain 2).
 * usage: pr_brute X < lines "tau q1,q2,..."   prints "HIT tau T a b e type" (a <= b). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 i128;
int *spf;
int divs(ll n, ll *o){int k=1;o[0]=1;while(n>1){int p=spf[n],e=0;while(n%p==0){n/=p;e++;}int k0=k;ll pw=1;for(int i=1;i<=e;i++){pw*=p;for(int j=0;j<k0;j++)o[k++]=o[j]*pw;}}return k;}
ll g(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
int main(int c,char**v){ ll X=atoll(v[1]); spf=calloc(4*X+3,sizeof(int)); for(ll i=2;i<=4*X+2;i++) if(!spf[i]) for(ll j=i;j<=4*X+2;j+=i) if(!spf[j]) spf[j]=i;
  char line[256],ts[200]; ll tau; static ll da[20000],de[20000];
  while(fgets(line,256,stdin)){ if(sscanf(line,"%lld %199s",&tau,ts)!=2) continue; int T[10],nt=0; char cp[200]; strcpy(cp,ts); for(char*t=strtok(cp,",");t;t=strtok(NULL,",")) T[nt++]=atoi(t);
    for(ll P=1;P<=X;P++){ int na=divs(P,da); for(int i=0;i<na;i++){ ll a=da[i], b=P/a; if(b<a||g(a,b)!=1) continue;
      int ne=divs(a+b,de); for(int j=0;j<ne;j++){ ll e=de[j]; ll m=4*P; int II=1,I=1;
        ll mm=m; while(mm>1){ ll p=spf[mm], pw=1; while(mm%p==0){mm/=p;pw*=p;} int inT=0; for(int t=0;t<nt;t++) if(T[t]==p) inT=1;
          ll eta = inT ? tau%pw : 1; if(((i128)eta+e)%pw) II=0; if(((i128)eta*(e%pw)+1)%pw) I=0; }
        if(II||I) printf("HIT %lld %s %lld %lld %lld %s\n",tau,ts,a,b,e,II?"II":"I"); } } } }
}
