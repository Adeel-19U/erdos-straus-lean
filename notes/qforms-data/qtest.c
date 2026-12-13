/* Brief 110 (C2): do invariants coming from positive-definite forms predict Erdos-Straus witnesses?
   For hard primes p < PMAX (p mod 840 in Mordell's six classes) compute
     W(p,e) = [some divisor d of (p+e)/4 or (ep+1)/4 has d = -1 mod e]   (a = 1 divisor condition, both kinds)
   for e in a test set, and the least e = 3 mod 4 with W(p,e) (cap 400).
   Invariants: Gaussian rep p = a^2+b^2 (a odd), g_e = (ab)^2 mod e (the class of pi = a+bi in F_{e^2}
   beyond its norm, modulo units and conjugation); x^2+32y^2 (8 | h(-4p)); x^2+64y^2 ((2/p)_4 = 1).
   Output: TSV per prime.  gcc -O3 -o qtest qtest.c -lm ; ./qtest PMAX > out.tsv */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64;
static int *pr; static int npr;
static void sieve(int n){ char *c=calloc(n+1,1); pr=malloc(sizeof(int)*n/2); npr=0;
  for(int i=2;i<=n;i++){ if(!c[i]){pr[npr++]=i; for(long j=(long)i*i;j<=n;j+=i)c[j]=1;} } free(c);}
static int isprime(u64 n){ if(n<2)return 0; for(int i=0;i<npr && (u64)pr[i]*pr[i]<=n;i++) if(n%pr[i]==0) return n==(u64)pr[i]; return 1;}
static int good(u64 N,int e){ /* does N have a divisor = -1 mod e ? */
  static unsigned char reach[512], nr[512];
  memset(reach,0,e); reach[1%e]=1;
  u64 m=N;
  for(int i=0;i<npr && (u64)pr[i]*pr[i]<=m;i++){ int q=pr[i]; if(m%q) continue;
    int k=0; while(m%q==0){m/=q;k++;}
    memcpy(nr,reach,e);
    for(int r=0;r<e;r++) if(reach[r]){ u64 t=r; for(int j=0;j<k;j++){ t=t*(q%e)%e; nr[t]=1; } }
    memcpy(reach,nr,e);
    if(reach[e-1]) return 1; }
  if(m>1){ memcpy(nr,reach,e); for(int r=0;r<e;r++) if(reach[r]) nr[(u64)r*(m%e)%e]=1; memcpy(reach,nr,e);}
  return reach[e-1];
}
static int W(u64 p,int e){ return good((p+e)/4,e) || good(((u64)e*p+1)/4,e); }
static int repr(u64 p,int c){ for(u64 y=1;(u64)c*y*y<p;y++){ u64 r=p-(u64)c*y*y; u64 x=(u64)sqrtl((long double)r); while(x*x>r)x--; while((x+1)*(x+1)<=r)x++; if(x*x==r) return 1;} return 0;}
int main(int argc,char**argv){ u64 PMAX=strtoull(argv[1],0,10); sieve(200000);
  int exc[6]={1,121,169,289,361,529}; int E[]={11,19,23,31,43,47,59,67}; int nE=8;
  printf("p\ta\tb\tleast_e\tx2_32y2\tx2_64y2");
  for(int j=0;j<nE;j++) printf("\tW%d\tg%d",E[j],E[j]); printf("\n");
  for(u64 p=841;p<PMAX;p+=24){ int r=p%840,h=0; for(int i=0;i<6;i++) if(r==exc[i]) h=1; if(!h||!isprime(p)) continue;
    u64 a=0,b=0; for(b=2;b*b<p;b+=2){ u64 t=p-b*b; u64 s=(u64)sqrtl((long double)t); while(s*s>t)s--; while((s+1)*(s+1)<=t)s++; if(s*s==t){a=s;break;} }
    int le=0; for(int e=3;e<=400;e+=4) if(W(p,e)){le=e;break;}
    printf("%llu\t%llu\t%llu\t%d\t%d\t%d",p,a,b,le,repr(p,32),repr(p,64));
    for(int j=0;j<nE;j++){ int e=E[j]; u64 g=(a%e)*(b%e)%e; g=g*g%e; printf("\t%d\t%llu",W(p,e),g);} printf("\n"); }
  return 0; }
