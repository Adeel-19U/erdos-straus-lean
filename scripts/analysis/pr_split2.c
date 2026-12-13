/* pr_split2.c -- split witness classes containing eta(tau;T), fast version of pr_split.c.   [computed]
 * Same problem and same output as pr_split.c (notes/p-residues.md §2, §6): for every coprime pair (A,B) of
 * T-smooth numbers with A <= B <= L, find every reduced witness class a = A a1, b = B b1 (a1,b1 T-free,
 * a1,b1 >= 1 unbounded), e = 4k a1 b1 - 1, c e = a + b, with  AB | tau + e (II)  or  AB | tau e + 1 (I).
 * EXHAUSTIVE for T-parts <= L; cost about sqrt(B) per pair instead of (A+B) log(A+B). L <= 1e12 (all products fit in 128 bits).
 *
 * Let r = -tau (II) or -1/tau (I) mod AB, so e = r (mod AB).  From c e = A a1 + B b1:
 *   (m1)  A a1 = c r (mod B)        (m2)  B b1 = c r (mod A).
 * Case a1 <= b1.  c(4k a1 - 1) <= A + B, so 3 c a1 <= A + B, and by (m1) a1 = c*rho (mod B), rho = r/A.
 *   The lattice points (c, a1) are listed via c <= sqrt(N) or a1 <= sqrt(N) (N = (A+B)/3).  For each,
 *   b1 = (A a1 + c)/d' with d' = 4kc a1 - B, 1 <= d' <= (A a1 + c)/a1: loop over k, or over b1 = c*sigma
 *   (mod A), sigma = r/B, b1 <= A a1 + c, whichever is shorter.
 * Case b1 <= a1.  a1 = (B b1 + c)/d with d = 4kc b1 - A, 1 <= d <= B + c/b1 <= B + (A+B)/3.
 *   Multiplying a1 d = c (mod B) by A and using (m1): c (r d - A) = 0 (mod B).  With g = gcd(c, B):
 *   d = A/r (mod B/g), and 4g | d + A.  For each divisor g of B, list the d in that progression (CRT),
 *   factor m = (d + A)/4 = k c b1, and try every c | m with gcd(c,B) = g and every b1 | m/c.
 * If 2 is in T (F = 1 below): the off-T part of 4ab is a1 b1 and the T-part is 4AB, so e = k a1 b1 - 1, the
 * T-condition is mod 4AB, and every 4 above becomes F = 1.  The bounds become c a1 <= 2(A+B) (resp. c b1) except
 * when k a1 = 1 (resp. k b1 = 1), which caseF1 lists from the divisors of A + B.
 * Every candidate is re-checked directly from the definition (e | a+b, 4ab | e+1 off T, T-condition).
 * usage: pr_split2 L [Amin] [all]  < lines "tau q1,q2,..."   (Amin default 2 = split only; 1 adds one-sided;
 *        all = 1 prints every hit as "HIT tau T type A B a b e"). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll; typedef __int128 i128;
static int T[8], nt; static ll tau;
static int F = 4;   /* 4 if 2 is not in T (off-T part of 4ab is 4 a1 b1); 1 if 2 is in T (off-T part a1 b1, T-part 4AB) */
static ll sm[1<<16]; static int nsm;
static void gen(int i, ll v, ll L){ if(i==nt){ sm[nsm++]=v; return; } for(ll p=v; ; p*=T[i]){ gen(i+1,p,L); if(p>L/T[i]) break; } }
static ll gcdl(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ ll t=a%b; a=b; b=t; } return a; }
static ll egcd(ll a, ll b, ll *x, ll *y){ if(!b){*x=1;*y=0;return a;} ll x1,y1; ll g=egcd(b,a%b,&x1,&y1); *x=y1; *y=x1-(a/b)*y1; return g; }
static ll inv(ll a, ll m){ ll x,y; a%=m; if(a<0)a+=m; ll g=egcd(a,m,&x,&y); if(g!=1) return -1; x%=m; if(x<0)x+=m; return x; }
static ll md(i128 a, ll m){ ll r=(ll)(a%m); return r<0?r+m:r; }
static int tfree(i128 x){ for(int i=0;i<nt;i++) if(x%T[i]==0) return 0; return 1; }
static void pr(i128 x){ char s[64]; int n=0; if(x==0){printf("0");return;} while(x){ s[n++]='0'+(int)(x%10); x/=10;} while(n) putchar(s[--n]); }
static int printall; static long hits; static char tstr[256];
static int primes[200000], np;
/* hits are recorded to avoid double counting the a1 = b1 overlap and the two types */
#define HMAX 100000
static i128 ha[HMAX], hb[HMAX], he[HMAX]; static int nh;
static void found(ll A, ll B, i128 a1, i128 b1, ll k){
  if(a1<1||b1<1) return; if(!tfree(a1)||!tfree(b1)) return;
  i128 a=(i128)A*a1, b=(i128)B*b1, e=(i128)F*k*a1*b1-1;
  if((a+b)%e) return;
  /* T-part of 4ab, prime by prime: q^v(AB) for odd q, 2^(v(AB)+2) if 2 is in T */
  int okII=1, okI=1;
  for(int i=0;i<nt;i++){ ll q=T[i], pw = q==2 ? 4 : 1; ll x=A*1; while(x%q==0){x/=q;pw*=q;} x=B; while(x%q==0){x/=q;pw*=q;}
    if(pw==1) continue;
    if(((i128)tau+e)%pw) okII=0;
    if(((i128)(tau%pw)*(e%pw)+1)%pw) okI=0; }
  int ty = okII ? 2 : okI ? 1 : 0;
  if(!ty) return;
  /* direct check from the definition: the T-part of 4ab is AB (a1, b1 T-free), the rest is 4 a1 b1;
     II: e = -eta (mod 4ab), I: eta e = -1 (mod 4ab), eta = tau on T and 1 off T; and e | a + b. */
  i128 off=(i128)F*a1*b1; int ok = (a+b)%e==0 && (e+1)%off==0 && tfree(a1*b1);
  for(int i=0;i<nt;i++){ if(A%T[i]==0&&B%T[i]==0) ok=0; }
  if(!ok){ fprintf(stderr,"direct check failed\n"); exit(1); }
  for(int i=0;i<nh;i++) if(ha[i]==a&&hb[i]==b&&he[i]==e) return;
  if(nh<HMAX){ ha[nh]=a; hb[nh]=b; he[nh]=e; nh++; }
  hits++;
  if(printall){ printf("HIT %lld %s %s %lld %lld ",tau,tstr,ty==2?"II":"I",A,B); pr(a); putchar(' '); pr(b); putchar(' '); pr(e); putchar('\n'); }
}
/* case a1 <= b1, given (c, a1): find all k */
static long work;
static void caseA_point(ll A, ll B, ll c, ll a1, ll sigma){
  i128 M=(i128)A*a1+c;                 /* b1 * d' = M */
  i128 step=(i128)F*c*a1;
  ll kmin = (ll)(B/step)+1;            /* d' >= 1 */
  i128 dmax = M/a1;                    /* b1 >= a1 */
  if((i128)kmin*step - B > dmax) return;
  i128 kcount = (dmax + B)/step - kmin + 1;
  i128 bcount = A>1 ? M/A + 1 : M;     /* b1 = c sigma mod A, a1 <= b1 <= M */
  if(kcount <= bcount){
    for(ll k=kmin; (i128)k*step - B <= dmax; k++){ work++; i128 d=(i128)k*step-B; if(M%d==0) found(A,B,a1,M/d,k); }
  } else {
    ll b0 = A>1 ? md((i128)c*sigma, A) : 0; if(b0==0) b0=A;
    for(i128 b1=b0; b1<=M; b1+=A){ work++; if(b1<a1) continue; if(M%b1) continue; i128 d=M/b1; if((d+B)%step) continue; found(A,B,a1,b1,(ll)((d+B)/step)); }
  }
}
static void caseA(ll A, ll B, ll rA, ll rB){
  ll N = F==4 ? (A+B)/3 : 2*(A+B); if(N<1) return; ll S=(ll)sqrtl((long double)N); while(S*S>N) S--; while((S+1)*(S+1)<=N) S++;
  ll rho = md((i128)rB*inv(A%B,B), B), rhoi = inv(rho,B);
  ll sigma = A>1 ? md((i128)rA*inv(B%A,A), A) : 0;
  ll a0=0; for(ll c=1;c<=S;c++){ a0+=rho; if(a0>=B) a0-=B; ll s=a0?a0:B; if((i128)c*s>N) continue; for(ll a1=s; (i128)c*a1<=N; a1+=B) caseA_point(A,B,c,a1,sigma); }
  ll c0=0; for(ll a1=1;a1<=S;a1++){ c0+=rhoi; if(c0>=B) c0-=B; ll s=c0?c0:B; for(ll c=s; (i128)c*a1<=N; c+=B) if(c>S) caseA_point(A,B,c,a1,sigma); }
}
/* factorisation by trial division (m <= 6e12 < 2.6e6^2) */
static int fp[32], fe[32], nf;
static void factor(ll m){ nf=0; for(int i=0;i<np && (ll)primes[i]*primes[i]<=m;i++){ int p=primes[i]; if(m%p==0){ fp[nf]=p; fe[nf]=0; while(m%p==0){m/=p;fe[nf]++;} nf++; } } if(m>1){ fp[nf]=(int)m; fe[nf]=1; nf++; } }
static ll dv[1<<15]; static int ndv;
static void alldiv(void){ ndv=1; dv[0]=1; for(int i=0;i<nf;i++){ int k0=ndv; ll pw=1; for(int j=1;j<=fe[i];j++){ pw*=fp[i]; for(int t=0;t<k0;t++) dv[ndv++]=dv[t]*pw; } } }
/* CRT: x = r1 mod m1, x = r2 mod m2 -> x = r mod lcm, returns 0 if inconsistent */
static int crt(ll r1, ll m1, ll r2, ll m2, ll *r, ll *m){
  ll x,y; ll g=egcd(m1,m2,&x,&y); if((r2-r1)%g) return 0;
  ll l=m1/g*m2; i128 t=(i128)(r2-r1)/g*x % (m2/g); i128 res=r1+(i128)m1*t; *r=md(res,l); *m=l; return 1;
}
static void caseB(ll A, ll B, ll rB){
  ll cmax = F==4 ? (A+B)/3 : 2*(A+B), Dmax = B + cmax;
  /* divisors g of B */
  ll gs[4096]; int ng=1; gs[0]=1; { ll m=B; for(int i=0;i<nt;i++){ int k0=ng; ll pw=1; while(m%T[i]==0){ m/=T[i]; pw*=T[i]; for(int t=0;t<k0;t++) gs[ng++]=gs[t]*pw; } } }
  for(int gi=0; gi<ng; gi++){
    ll g=gs[gi], Bg=B/g; ll d1 = Bg>1 ? md((i128)(A%Bg)*inv(rB%Bg,Bg), Bg) : 0;
    ll R,Mo; if(!crt(d1,Bg, md(-(i128)A,F*g),F*g, &R,&Mo)) continue;
    ll d0 = R==0 ? Mo : R;
    for(ll d=d0; d<=Dmax; d+=Mo){
      work++;
      ll m=(d+A)/F; factor(m); alldiv(); int nd=ndv; static ll dd[1<<15]; memcpy(dd,dv,nd*sizeof(ll));
      for(int i=0;i<nd;i++){ ll c=dd[i]; if(c>cmax) continue; if(gcdl(c,B)!=g) continue; ll mc=m/c;
        for(int j=0;j<nd;j++){ ll b1=dd[j]; if(mc%b1) continue; ll k=mc/b1;
          i128 num=(i128)B*b1+c; if(num%d) continue; found(A,B,num/d,b1,k); } }
    }
  }
}
/* F = 1 only: k a1 = 1 or k b1 = 1, not covered by the bounds above.  k = a1 = 1: c(b1 - 1) = A + B b1, so
   c = B + t with t | A + B and b1 = (A + B + t)/t.  Symmetric for k = b1 = 1. */
static void caseF1(ll A, ll B){
  ll s=A+B; factor(s); alldiv(); int nd=ndv; static ll dd[1<<15]; memcpy(dd,dv,nd*sizeof(ll));
  for(int i=0;i<nd;i++){ ll t=dd[i]; work++;
    found(A,B,1,(s+t)/t,1);          /* a1 = 1, c = B + t */
    found(A,B,(s+t)/t,1,1); }        /* b1 = 1, c = A + t */
}
int main(int argc,char**argv){
  ll L=atoll(argv[1]); if(L>1000000000000LL){ fprintf(stderr,"L <= 1e12 (128-bit headroom)\n"); return 1; } ll Amin = argc>2 ? atoll(argv[2]) : 2; printall = argc>3 && atoi(argv[3]);
  for(int i=2;i<2600000;i++){ int ok=1; for(int j=0;j<np && primes[j]*primes[j]<=i;j++) if(i%primes[j]==0){ok=0;break;} if(ok) primes[np++]=i; }
  char line[512], ts[256];
  while(fgets(line,sizeof line,stdin)){
    if(sscanf(line,"%lld %255s",&tau,ts)!=2) continue;
    strcpy(tstr,ts); nt=0; char cp[256]; strcpy(cp,ts); for(char*t=strtok(cp,",");t;t=strtok(NULL,",")) T[nt++]=atoi(t);
    F=4; for(int i=0;i<nt;i++) if(T[i]==2) F=1;
    nsm=0; gen(0,1,L);
    hits=0; nh=0; work=0; long npairs=0;
    for(int i=0;i<nsm;i++) for(int j=0;j<nsm;j++){
      ll A=sm[i], B=sm[j]; if(A>B || A<Amin) continue; if(gcdl(A,B)!=1) continue; if(A==1&&B==1&&F==4) continue;  /* F=1: T-part 4 */
      npairs++;
      /* r = -tau (II) or -1/tau (I), needed only mod A and mod B */
      ll rA[2]={ A>1?md(-(i128)tau,A):0, A>1?md(-(i128)inv(md(tau,A),A),A):0 };
      ll rB[2]={ md(-(i128)tau,B), md(-(i128)inv(md(tau,B),B),B) };
      for(int t=0;t<2;t++){ caseA(A,B,rA[t],rB[t]); caseB(A,B,rB[t]); }
      if(F==1) caseF1(A,B);
    }
    printf("%lld %s L=%lld Amin=%lld: pairs=%ld hits=%ld work=%ld\n",tau,ts,L,Amin,npairs,hits,work); fflush(stdout);
  }
  return 0;
}
