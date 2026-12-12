/* xpoint.c -- least ab of a witness class containing a profinite point.   [computed]
 * The point eta = eta(r; Q): the integer r at every prime q in the set Q, and 1 at every other prime.
 * Witness classes:  II (a,b,e): e | a+b, eta = -e (mod 4ab);   I (a,b,e): e | a+b, gcd(e,4ab)=1, eta*e = -1 (mod 4ab).
 * For 4ab = A*B, B the Q-smooth part, A prime to Q:  II <=> A | e+1 and B | r+e;  I <=> A | e+1 and B | r*e+1.
 * Exhaustive over all ab <= Bmax (all a <= b, all e | a+b). Prints the least ab found (or 0) and the witness.
 * usage: xpoint Bmax r q1,q2,...   (several points: read "r q-list" lines from stdin if r = -) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef unsigned long long u64; typedef __int128 i128;
static int *spf; static int LIM;
static int divs(ll n, ll *out){ int k=1; out[0]=1; while(n>1){ int p=spf[n]; int e=0; while(n%p==0){n/=p;e++;} int k0=k; ll pw=1; for(int i=1;i<=e;i++){pw*=p; for(int j=0;j<k0;j++) out[k++]=out[j]*pw;} } return k; }
int main(int argc,char**argv){
  ll B=atoll(argv[1]); LIM=2*B+8; spf=calloc(LIM+1,sizeof(int));
  for(int i=2;i<=LIM;i++) if(!spf[i]) for(ll j=i;j<=LIM;j+=i) if(!spf[j]) spf[j]=i;
  char line[4096]; int many = strcmp(argv[2],"-")==0;
  while(1){
    i128 r; char ql[4000], qs[4000], rs[200];
    if(many){ if(!fgets(line,sizeof line,stdin)) break; if(sscanf(line,"%199s %3999s",rs,ql)!=2) continue; }
    else { strcpy(rs,argv[2]); strcpy(ql,argv[3]); }
    r=0; for(char*c=rs;*c;c++) r=r*10+(*c-'0');
    strcpy(qs,ql); int Q[64],nq=0; char*t=strtok(ql,","); while(t){Q[nq++]=atoi(t); t=strtok(NULL,",");}
    ll best=0,ba=0,bb=0,be=0; int bk=0;
    ll da[4096], de[4096];
    for(ll P=1;P<=B && !best;P++){
      /* B-part of 4P */
      ll m=4*P, Bp=1; for(int i=0;i<nq;i++){ while(m%Q[i]==0){m/=Q[i];Bp*=Q[i];} } ll A=m;  /* 4P = A*Bp */
      int na=divs(P,da);
      for(int i=0;i<na && !best;i++){ ll a=da[i], b=P/a; if(b<a) continue;
        int ne=divs(a+b,de);
        for(int j=0;j<ne;j++){ ll e=de[j]; if(e%4!=3) continue; if((e+1)%A) continue;
          ll rm=(ll)(r%Bp);
          if((rm+e)%Bp==0){best=P;ba=a;bb=b;be=e;bk=2;break;}
          if((u64)((i128)rm*e%Bp+1)%Bp==0){ /* gcd(e,4ab)=1 follows: e = -1 mod A, and r e = -1 mod Bp */ best=P;ba=a;bb=b;be=e;bk=1;break;}
        }
      }
    }
    printf("%s\t%s\t%lld\t%d\t%lld\t%lld\t%lld\n", rs, qs, best, bk, ba, bb, be);
    fflush(stdout);
    if(!many) break;
  }
  return 0;
}
