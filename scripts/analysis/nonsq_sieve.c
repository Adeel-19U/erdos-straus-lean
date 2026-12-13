/* nonsq_sieve.c (Brief 64): for every tau <= T, look for an odd prime power Z = l^t, l ∤ tau, with
 * Z | a + tau*c and Z ≡ -d (mod 4ac) for some d | a+c, over coprime pairs (a,c) in a fixed order
 * (by 4ac). Each hit gives a solution of (★) with that Z (notes/nonsq.md, Lemma 1).
 * Output per pair: how many tau newly resolved; at the end the unresolved tau (should be exactly the squares).
 * Usage: ./nonsq_sieve T NPAIRS [hits_file]   (hits_file: "tau a c Z" for the first hit of every tau)  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef long long ll;
static int gcd(int x,int y){while(y){int t=x%y;x=y;y=t;}return x;}
int main(int argc,char**argv){
  ll T=atoll(argv[1]); int NP=atoi(argv[2]); FILE*hf=argc>3?fopen(argv[3],"w"):NULL;
  /* pairs */
  int pa[4096],pc[4096],np=0;
  for(int q=4;np<NP;q+=4) for(int a=1;a*a<=0+q/4*1000000 && a<=q/4;a++){int c=(q/4)/a; if(a*c!=q/4)continue; if(gcd(a,c)!=1)continue; if(np<NP){pa[np]=a;pc[np]=c;np++;}}
  int amax=0,cmax=0; for(int i=0;i<np;i++){if(pa[i]>amax)amax=pa[i]; if(pc[i]>cmax)cmax=pc[i];}
  u64 maxN=(u64)amax+(u64)T*cmax; ll P=(ll)sqrtl((long double)maxN)+2;
  char*comp=calloc(P+1,1); ll*pr=malloc(sizeof(ll)*(P/2+10)); ll npr=0;
  for(ll i=2;i<=P;i++){if(!comp[i]){pr[npr++]=i; for(ll j=i*i;j<=P;j+=i)comp[j]=1;}}
  u64*rem=malloc(sizeof(u64)*(T+1)); int*done=calloc(T+1,sizeof(int)); /* done = 1+pair index */
  ll left=T;
  for(int pi=0;pi<np;pi++){
    int a=pa[pi],c=pc[pi]; ll q=4LL*a*c; char*ok=calloc(q,1);
    for(int d=1;d<=a+c;d++) if((a+c)%d==0) ok[((-d)%q+q)%q]=1;
    for(ll t=1;t<=T;t++) rem[t]=(u64)a+(u64)c*t;
    ll newc=0;
    for(ll i=0;i<npr;i++){ll p=pr[i]; if(c%p==0) continue;
      /* a + c t ≡ 0 mod p -> t ≡ -a c^{-1} */
      ll ci=1,b=c%p,e=p-2,m=p; ll base=b; ci=1; while(e){if(e&1)ci=(__int128)ci*base%m; base=(__int128)base*base%m; e>>=1;}
      ll t0=((p-(a%p))%p)*ci%p; if(t0==0)t0=p;
      for(ll t=t0;t<=T;t+=p){ u64 Z=1; int hit=0;
        while(rem[t]%p==0){rem[t]/=p; Z*=p; if(p>2 && ok[Z%q]) hit=1;}
        if(hit && !done[t] && t%p){done[t]=1+pi; newc++; if(hf){ /* record smallest such Z */
            u64 z=1,N=(u64)a+(u64)c*t; while(N%p==0){N/=p;z*=p; if(ok[z%q])break;} fprintf(hf,"%lld %d %d %llu\n",t,a,c,z);} }
      }
    }
    for(ll t=1;t<=T;t++) if(rem[t]>1 && !done[t]){u64 l=rem[t]; if(l>2 && ok[l%q] && t%l){done[t]=1+pi;newc++; if(hf)fprintf(hf,"%lld %d %d %llu\n",t,a,c,l);}}
    left-=newc; printf("pair %d (a,c)=(%d,%d) new %lld left %lld\n",pi,a,c,newc,left); fflush(stdout);
    free(ok);
  }
  /* unresolved */
  ll nsq=0,nonsq=0; for(ll t=1;t<=T;t++) if(!done[t]){ll s=(ll)sqrtl((long double)t); while(s*s>t)s--; while((s+1)*(s+1)<=t)s++; if(s*s==t)nsq++; else {nonsq++; if(nonsq<=30)printf("UNRESOLVED non-square %lld\n",t);}}
  printf("unresolved: %lld squares, %lld non-squares\n",nsq,nonsq);
  /* squares resolved? (would contradict Brief 55) */
  ll sqres=0; for(ll s=1;s*s<=T;s++) if(done[s*s]) sqres++; printf("squares resolved (must be 0): %lld\n",sqres);
  if(hf)fclose(hf);
}
