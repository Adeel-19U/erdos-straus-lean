/* cond_families.c -- Brief 31 (divisor-conditional families).  [computed]
 *
 * Conditions C(T,e,a), T in {II, I}, e = 3 mod 4, a >= 1:
 *   N = (p+e)/4 (T = II)  or  N = (e*p+1)/4 (T = I);
 *   C(T,e,a) holds  iff  a | N and N/a has a divisor d with d = -a (mod e).
 * Witness: (a, d, e), i.e. witOK kind 2 = (2,a,d,e) for T = II and
 *          kind 1 = (1,a,d,(a+d)/e) for T = I.  Every witness found is
 *          re-checked against the witOK equations before it is counted.
 * For every prime p in [lo,hi) with p mod 840 in Mordell's six classes, writes
 * one binary record: u32 p, u16 k, u16 eII, u16 eI, then k u16 condition ids,
 *   id = (T*NE + ei)*A + (a-1),  e = 3 + 4*ei,  ei < NE,  a <= A;
 * eII / eI = least e (any a, b; 0 if none <= EMAX) for a cross-check with
 * least_witness.c.
 * Build: gcc -O3 -march=native -o cond_families cond_families.c
 * Usage: cond_families lo hi out.bin [NE] [A]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n); if(x==1||x==n-1)continue; int ok=0;
    for(int r=1;r<s;r++){x=mulmod(x,x,n); if(x==n-1){ok=1;break;}} if(!ok)return 0;} return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){ if(n%2==0)return 2; for(u64 c=1;;c++){ u64 x=2,y=2,g=1;
    while(g==1){x=(mulmod(x,x,n)+c)%n; y=(mulmod(y,y,n)+c)%n; y=(mulmod(y,y,n)+c)%n; g=gcdu(x>y?x-y:y-x,n);}
    if(g!=n)return g;}}
static int smallp[600]; static int nsmall=0;
static int factor(u64 n,u64*pr,int*ex){ int k=0;
  for(int i=0;i<nsmall&&(u64)smallp[i]*smallp[i]<=n;i++){u64 q=smallp[i]; if(n%q==0){int e=0;while(n%q==0){n/=q;e++;}pr[k]=q;ex[k]=e;k++;}}
  u64 st[64];int sp=0; if(n>1)st[sp++]=n;
  while(sp){u64 m=st[--sp]; if(m==1)continue; if(isprime64(m)){int f=-1;for(int i=0;i<k;i++)if(pr[i]==m)f=i; if(f>=0)ex[f]++; else{pr[k]=m;ex[k]=1;k++;} continue;}
    u64 d=rho(m); st[sp++]=d; st[sp++]=m/d;}
  return k;}
static int divisors(u64 n,u64*out){u64 pr[64];int ex[64];int k=factor(n,pr,ex);int c=1;out[0]=1;
  for(int i=0;i<k;i++){int c0=c;u64 pw=1;for(int e=1;e<=ex[i];e++){pw*=pr[i];for(int j=0;j<c0;j++)out[c++]=out[j]*pw;}}return c;}
static int check_wit(int T,u64 p,u64 a,u64 b,u64 e){ /* witOK equations, from the definition */
  if(!a||!b||(a+b)%e)return 0;
  if(T==0) return (u128)(p+e)%((u128)4*a*b)==0;           /* kind 2 (2,a,b,e)            */
  u64 c=(a+b)/e; return ((u128)p*(a+b)+c)%((u128)4*a*b*c)==0; } /* kind 1 (1,a,b,c)    */

int main(int argc,char**argv){
  if(argc<4){fprintf(stderr,"usage: lo hi out.bin [NE] [A]\n");return 1;}
  u64 lo=strtoull(argv[1],0,10),hi=strtoull(argv[2],0,10); FILE*out=fopen(argv[3],"wb");
  int NE=argc>4?atoi(argv[4]):25, A=argc>5?atoi(argv[5]):64;
  if(2*NE*A>65535){fprintf(stderr,"too many ids\n");return 1;}
  for(int q=2;nsmall<600;q++){int ok=1;for(int d=2;d*d<=q;d++)if(q%d==0){ok=0;break;} if(ok)smallp[nsmall++]=q;}
  static const int EXC[6]={1,121,169,289,361,529}; char hard[840]={0}; for(int i=0;i<6;i++)hard[EXC[i]]=1;
  u64 sq=(u64)sqrt((double)hi)+2; char*cs=calloc(sq+1,1); u64*bp=malloc(sizeof(u64)*(sq/2+10)); int nb=0;
  for(u64 i=2;i<=sq;i++)if(!cs[i]){bp[nb++]=i;for(u64 j=i*i;j<=sq;j+=i)cs[j]=1;}
  const u64 SEG=1<<22; char*seg=malloc(SEG); u64 D[20000]; uint16_t ids[65536]; char*mark=calloc(65536,1);
  long nprimes=0;
  for(u64 L=lo;L<hi;L+=SEG){u64 R=L+SEG<hi?L+SEG:hi; memset(seg,1,R-L);
    for(int i=0;i<nb;i++){u64 q=bp[i]; if(q*q>=R)break; u64 s=(L+q-1)/q*q; if(s<q*q)s=q*q; for(u64 j=s;j<R;j+=q)seg[j-L]=0;}
    for(u64 p=L;p<R;p++){ if(!seg[p-L]||p<2||!hard[p%840])continue;
      int k=0; uint16_t le[2]={0,0};
      for(int T=0;T<2;T++)for(int ei=0;ei<NE;ei++){ u64 e=3+4*ei;
        u64 N = T==0 ? (p+e)/4 : (u64)(((u128)p*e+1)/4);
        int nd=divisors(N,D);
        for(int i=0;i<nd;i++){u64 a=D[i]; u64 M=N/a; int hit=0;
          if(a>A && le[T]) continue;          /* only needed for the full least-e check */
          for(int j=0;j<nd;j++){u64 d=D[j]; if(M%d||(a+d)%e)continue;
            if(!check_wit(T,p,a,d,e)){fprintf(stderr,"CHECK FAIL %llu T%d e%llu a%llu d%llu\n",p,T,e,a,d);return 2;}
            hit=1;break;}
          if(!hit)continue;
          if(!le[T])le[T]=(uint16_t)e;
          if(a<=(u64)A){int id=(T*NE+ei)*A+(int)(a-1); if(!mark[id]){mark[id]=1;ids[k++]=(uint16_t)id;}}
        }
      }
      for(int i=0;i<k;i++)mark[ids[i]]=0;
      uint32_t p32=(uint32_t)p; uint16_t kk=(uint16_t)k;
      fwrite(&p32,4,1,out); fwrite(&kk,2,1,out); fwrite(le,2,2,out); fwrite(ids,2,k,out); nprimes++;
    }
  }
  fclose(out); fprintf(stderr,"%ld primes\n",nprimes); return 0;}
