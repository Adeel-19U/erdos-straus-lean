/* least_witness.c -- Brief 15 (per-prime attack), data part.  [computed]
 *
 * For every prime p in [lo, hi) with p mod 840 in Mordell's six classes
 * {1,121,169,289,361,529}, compute
 *   n2, q2   : least and second-least prime that is a quadratic non-residue mod p
 *   Q1       : least prime q != n2 with p mod q != 1  ("1 elsewhere" depth)
 *   eII, eI  : least e for which a Type II / Type I witness exists with any a, b:
 *              II: e | a+b and 4ab | p+e ;  I: e | a+b and 4ab | p*e+1
 *              (witOK kind 2 = (2,a,b,e); kind 1 = (1,a,b,(a+b)/e) at modulus 4ab(a+b)/e)
 *   PII, PI  : least ab (so least 4ab = 4P) for which a Type II / Type I witness exists
 *   Mmin     : least witOK modulus over both kinds (II: 4ab, I: 4ab(a+b)/e)
 * Output: one line per prime, tab separated.
 * Pruning used in the ab search: ab must be a quadratic non-residue mod p
 * (Lean: Optimality/PrimeConstraint.lean, prime_solution_constraint, since p = 1 mod 4).
 * Every witness reported is re-checked directly (check_wit) before it is printed.
 * Build: gcc -O3 -march=native -o least_witness least_witness.c -lm
 * Usage: least_witness lo hi [Pcap] [Ecap]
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
static u64 rho(u64 n){ if(n%2==0)return 2; for(u64 c=1;;c++){ u64 y=2,x,g=1,q=1,ys=2; u64 m=128,r=1;
    do{ x=y; for(u64 i=0;i<r;i++) y=(mulmod(y,y,n)+c)%n; u64 k=0;
      do{ ys=y; for(u64 i=0;i<m&&i<r-k;i++){ y=(mulmod(y,y,n)+c)%n; q=mulmod(q, x>y?x-y:y-x, n);} g=gcdu(q,n); k+=m;}while(k<r&&g==1);
      r<<=1;}while(g==1);
    if(g==n){ do{ ys=(mulmod(ys,ys,n)+c)%n; g=gcdu(x>ys?x-ys:ys-x,n);}while(g==1);} if(g!=n)return g; }}
static int smallp[400]; static int nsmall=0;
static int factor(u64 n,u64*pr,int*ex){ int k=0;
  for(int i=0;i<nsmall&&(u64)smallp[i]*smallp[i]<=n;i++){u64 q=smallp[i]; if(n%q==0){int e=0;while(n%q==0){n/=q;e++;}pr[k]=q;ex[k]=e;k++;}}
  u64 st[64];int sp=0; if(n>1)st[sp++]=n;
  while(sp){u64 m=st[--sp]; if(m==1)continue; if(isprime64(m)){int f=-1;for(int i=0;i<k;i++)if(pr[i]==m)f=i; if(f>=0)ex[f]++; else{pr[k]=m;ex[k]=1;k++;} continue;}
    u64 d=rho(m); st[sp++]=d; st[sp++]=m/d;}
  return k;}
static int divisors(u64 n,u64*out){u64 pr[64];int ex[64];int k=factor(n,pr,ex);int c=1;out[0]=1;
  for(int i=0;i<k;i++){int c0=c;u64 pw=1;for(int e=1;e<=ex[i];e++){pw*=pr[i];for(int j=0;j<c0;j++)out[c++]=out[j]*pw;}}return c;}
/* Jacobi symbol (a/n), n odd */
static int jacobi(u64 a,u64 n){int t=1;a%=n;while(a){while(!(a&1)){a>>=1;u64 r=n&7;if(r==3||r==5)t=-t;}u64 x=a;a=n;n=x;if((a&3)==3&&(n&3)==3)t=-t;a%=n;}return n==1?t:0;}

/* direct check of a witOK witness against p (no modulus reduction needed: p itself) */
static int check_wit(int kind,u64 p,u64 a,u64 b,u64 c){
  if(!a||!b||!c)return 0;
  if(kind==2) return (a+b)%c==0 && (u128)(p+c)%((u128)4*a*b)==0;
  return ((u128)p*(a+b)+c)%((u128)4*a*b*c)==0;}

/* precomputed divisor lists up to LIM for the ab search */
static int LIM; static int *dstart,*dlist;
static void build_divs(int L){LIM=L; dstart=calloc(L+2,sizeof(int)); for(int d=1;d<=L;d++)for(int m=d;m<=L;m+=d)dstart[m+1]++;
  for(int i=1;i<=L+1;i++)dstart[i]+=dstart[i-1]; dlist=malloc(sizeof(int)*dstart[L+1]); int*pos=malloc(sizeof(int)*(L+1)); memcpy(pos,dstart,sizeof(int)*(L+1));
  for(int d=1;d<=L;d++)for(int m=d;m<=L;m+=d)dlist[pos[m]++]=d; free(pos);}

int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: lo hi [Pcap] [Ecap]\n");return 1;}
  u64 lo=strtoull(argv[1],0,10),hi=strtoull(argv[2],0,10); int Pcap=argc>3?atoi(argv[3]):200000; int Ecap=argc>4?atoi(argv[4]):100000;
  for(int q=2;nsmall<400;q++){int ok=1;for(int d=2;d*d<=q;d++)if(q%d==0){ok=0;break;} if(ok)smallp[nsmall++]=q;}
  build_divs(Pcap+2);
  static const int EXC[6]={1,121,169,289,361,529}; char hard[840]={0}; for(int i=0;i<6;i++)hard[EXC[i]]=1;
  u64 sq=(u64)sqrt((double)hi)+2; char*cs=calloc(sq+1,1); int*bp=malloc(sizeof(int)*(sq/2+10)); int nb=0;
  for(u64 i=2;i<=sq;i++)if(!cs[i]){bp[nb++]=i;for(u64 j=i*i;j<=sq;j+=i)cs[j]=1;}
  const u64 SEG=1<<22; char*seg=malloc(SEG); u64*D=malloc(sizeof(u64)*200000);
  printf("p\tn2\tq2\tQ1\teII\teI\tPII\tPI\tMmin\twitII_a\twitII_b\twitI_a\twitI_b\twitI_c\n");
  for(u64 L=lo;L<hi;L+=SEG){u64 R=L+SEG<hi?L+SEG:hi; memset(seg,1,R-L);
    for(int i=0;i<nb;i++){u64 q=bp[i]; if(q*q>=R)break; u64 s=(L+q-1)/q*q; if(s<q*q)s=q*q; for(u64 j=s;j<R;j+=q)seg[j-L]=0;}
    for(u64 p=L;p<R;p++){ if(!seg[p-L]||p<2||!hard[p%840])continue;
      /* residue data */
      int n2=0,q2=0,Q1=0; for(int i=0;i<nsmall;i++){int q=smallp[i]; if(q==2)continue; if(jacobi(q,p)==-1){if(!n2)n2=q;else if(!q2)q2=q;} if(n2&&q2)break;}
      for(int i=0;i<nsmall;i++){int q=smallp[i]; if(q==n2)continue; if(p%q!=1){Q1=q;break;}}
      /* least ab search (Type II and Type I), with least witOK modulus */
      long PII=-1,PI=-1; u128 Mbest=0; u64 wa2=0,wb2=0,wa1=0,wb1=0,wc1=0;
      for(long P=1;P<=Pcap;P++){
        if(Mbest && (u128)4*P>=Mbest && PII>0 && PI>0)break;
        if(jacobi(P,p)!=-1)continue;
        u64 M=4*(u64)P, r=p%M;
        for(int k=dstart[P];k<dstart[P+1];k++){u64 a=dlist[k]; u64 b=P/a; if(a>b)break; u64 s=a+b;
          u64 e=M-r; if(e<=s && s%e==0){ if(PII<0){PII=P;wa2=a;wb2=b;} if(!Mbest||M<Mbest)Mbest=M; }
          /* type I: e | s, e = 3 mod 4, r*e+1 = 0 mod M */
          for(int t=dstart[s];t<dstart[s+1];t++){u64 e1=dlist[t]; if((e1&3)!=3)continue; if(((u128)r*e1+1)%M==0){
              u64 c=s/e1; u128 Mi=(u128)M*c; if(PI<0){PI=P;wa1=a;wb1=b;wc1=c;} if(!Mbest||Mi<Mbest)Mbest=Mi; }}
        }
      }
      if(PII>0&&!check_wit(2,p,wa2,wb2,(4*(u64)PII-p%(4*(u64)PII)))){fprintf(stderr,"CHECK FAIL II %llu\n",p);return 2;}
      if(PI>0&&!check_wit(1,p,wa1,wb1,wc1)){fprintf(stderr,"CHECK FAIL I %llu\n",p);return 2;}
      /* least e search */
      long eII=-1,eI=-1;
      for(long e=3;e<=Ecap&&(eII<0||eI<0);e+=4){
        for(int typ=2;typ>=1;typ--){ if(typ==2&&eII>0)continue; if(typ==1&&eI>0)continue;
          u64 m = typ==2 ? (p+e)/4 : (u64)(((u128)p*e+1)/4);
          int nd=divisors(m,D); int found=0;
          for(int i=0;i<nd&&!found;i++){u64 a=D[i]; u64 ma=m/a; for(int j=0;j<nd;j++){u64 b=D[j]; if(b<a||ma%b)continue; if((a+b)%e==0){
                int ok = typ==2 ? check_wit(2,p,a,b,e) : check_wit(1,p,a,b,(a+b)/e);
                if(!ok){fprintf(stderr,"ECHECK FAIL %llu\n",p);return 2;} found=1;break;}}}
          if(found){ if(typ==2)eII=e; else eI=e; }
        }
      }
      unsigned long long Mout=(unsigned long long)Mbest;
      printf("%llu\t%d\t%d\t%d\t%ld\t%ld\t%ld\t%ld\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\n",p,n2,q2,Q1,eII,eI,PII,PI,Mout,wa2,wb2,wa1,wb1,wc1);
    }
  }
  return 0;}
