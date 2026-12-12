/* sunit_strip.c -- split witness classes containing eta(tau;{qa,qb}) with the qa-part A FIXED and the
 * qb-part B UNBOUNDED (any power of qb).  Exhaustive by the strip lemma, notes/sunit.md §2.   [computed]
 *
 * eta = tau at qa, qb; 1 elsewhere.  Reduced class (a,b,e), gcd(a,b)=1, a = A a1, b = B b1, A = qa^alpha,
 * B = qb^beta (beta >= 1; A = 1 gives the one-sided case with B any {qa,qb}-smooth number), e = 4k a1 b1 - 1,
 * c e = a + b.  The B-condition gives mu B = A a1 + tau c (II) or tau A a1 + c (I), and then
 *     (*_A)   4 mu k a1 b1 c = A (la b1 + mu) a1 + (lc b1 + mu) c,   (la,lc) = (1,tau) II, (tau,1) I.
 * With sigma = A la + lc, rho = A + 1, m = min(a1,c):   4 k m <= sigma/mu + rho/b1.   Regions:
 *   X: 2mu > sigma          => 2 k m b1 < rho      enumerate (k,b1,m), mu by divisors
 *   Y: 2mu <= sigma, 2b1 > rho => 2 mu k m < sigma  enumerate (k,mu,m), b1 by divisors
 *   Z: 2mu <= sigma, 2b1 <= rho                       enumerate (mu,b1,k), (W a1 - Pc)(W c - Pa) = Pa Pc
 * Every candidate is re-checked directly as a witness class containing eta.
 * usage: sunit_strip tau qa qb alpha_max [type: 0 both, 1 I, 2 II] [alpha_min]      prints hits and per-(A,type) counts. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 i128;
static ll tau, qa, qb; static int *spf; static ll SPF_N;
static long hits, cands;
static void pr(i128 x){ char s[64]; int n=0; if(x==0){printf("0");return;} if(x<0){putchar('-');x=-x;} while(x){ s[n++]='0'+(int)(x%10); x/=10;} while(n) putchar(s[--n]); }

/* direct check of a candidate (A, a1, b1, k, c, mu, type); returns 1 on a genuine class */
static int check(ll A, i128 a1, i128 b1, ll k, i128 c, i128 mu, int ty){
  cands++;
  if(a1<1||b1<1||c<1||mu<1) return 0;
  i128 num = ty==2 ? (i128)A*a1 + (i128)tau*c : (i128)tau*A*a1 + c;
  if(num % mu) return 0;
  i128 B = num/mu; if(B<2) return 0;
  /* B must be qb-power (A>1) or {qa,qb}-smooth (A=1) */
  i128 t=B; if(A>1){ while(t%qb==0) t/=qb; } else { while(t%qa==0) t/=qa; while(t%qb==0) t/=qb; }
  if(t!=1) return 0;
  if(a1%qa==0||a1%qb==0||b1%qa==0||b1%qb==0) return 0;
  i128 a=(i128)A*a1, b=B*b1, e=4*(i128)k*a1*b1-1;
  if((a+b)%e || (a+b)/e!=c) { fprintf(stderr,"identity fail\n"); exit(1); }
  i128 AB=(i128)A*B;
  int ok = ty==2 ? ((i128)tau+e)%AB==0 : (((i128)tau%AB)*(e%AB)%AB+1)%AB==0;
  if(!ok) return 0;
  hits++;
  printf("HIT %s A=%lld B=",ty==2?"II":"I",A); pr(B); printf(" a="); pr(a); printf(" b="); pr(b);
  printf(" e="); pr(e); printf("\n"); fflush(stdout);
  return 1;
}

/* divisors of n (n factored via spf of its listed components) */
static ll divs[1<<16]; static int nd;
static void divisors_of(ll *comp, int nc){
  ll pf[64]; int ex[64]; int np=0;
  for(int i=0;i<nc;i++){ ll x=comp[i];
    if(x>=SPF_N){ /* trial division fallback */
      for(ll p=2;p*p<=x;p++) while(x%p==0){ int j; for(j=0;j<np;j++) if(pf[j]==p) break; if(j==np){pf[np]=p;ex[np]=0;np++;} ex[j]++; x/=p; }
      if(x>1){ int j; for(j=0;j<np;j++) if(pf[j]==x) break; if(j==np){pf[np]=x;ex[np]=0;np++;} ex[j]++; }
      continue; }
    while(x>1){ ll p=spf[x]; int j; for(j=0;j<np;j++) if(pf[j]==p) break; if(j==np){pf[np]=p;ex[np]=0;np++;} ex[j]++; x/=p; }
  }
  nd=1; divs[0]=1;
  for(int j=0;j<np;j++){ int cur=nd; ll pp=1; for(int e=1;e<=ex[j];e++){ pp*=pf[j]; for(int i=0;i<cur;i++){ if(nd>=(1<<16)){fprintf(stderr,"too many divisors\n");exit(1);} divs[nd++]=divs[i]*pp; } } }
}

static void run(ll A, int ty){
  ll la = ty==2?1:tau, lc = ty==2?tau:1;
  ll sigma = A*la + lc, rho = A + 1;
  long h0=hits;
  /* ---- Region Y: (k, mu, m), 2 mu k m < sigma ---- */
  for(ll mu=1; 2*mu<sigma+0; mu++) for(ll k=1; 2*mu*k<sigma; k++) for(ll m=1; 2*mu*k*m<sigma; m++){
    /* side a1 = m: G = 4 mu k m - lc, H = G b1 - mu | A m mu (G + la), H = -mu mod G */
    ll G = 4*mu*k*m - lc;
    if(G>=1){ ll comp[4]={A>1?A:1, m, mu, G+la}; divisors_of(comp,4);
      i128 Nn=(i128)A*m*mu*(G+la);
      for(int i=0;i<nd;i++){ ll H=divs[i]; if((H+mu)%G) continue; ll b1=(H+mu)/G; if(b1<1) continue;
        i128 cG=(i128)A*m*la + Nn/H; if(cG%G) continue; check(A,m,b1,k,cG/G,mu,ty); } }
    /* side c = m: G' = 4 mu k m - A la, H = G' b1 - A mu | m mu (G' + A lc), H = -A mu mod G' */
    ll G2 = 4*mu*k*m - A*la;
    if(G2>=1){ ll comp[3]={m, mu, G2 + A*lc}; divisors_of(comp,3);
      i128 Nn=(i128)m*mu*(G2+A*lc);
      for(int i=0;i<nd;i++){ ll H=divs[i]; if((H+A*mu)%G2) continue; ll b1=(H+A*mu)/G2; if(b1<1) continue;
        i128 aG=(i128)m*lc + Nn/H; if(aG%G2) continue; check(A,aG/G2,b1,k,m,mu,ty); } }
  }
  /* ---- Region X: (k, b1, m), 2 k m b1 < rho ---- */
  for(ll b1=1; 2*b1<rho; b1++) for(ll k=1; 2*k*b1<rho; k++) for(ll m=1; 2*k*m*b1<rho; m++){
    /* side a1 = m: G = 4 k m b1 - 1, H = G c - A m | b1 A m (la G + lc), H = -A m mod G */
    ll G = 4*k*m*b1 - 1;
    { ll comp[4]={b1, A>1?A:1, m, la*G+lc}; divisors_of(comp,4);
      i128 Nn=(i128)b1*A*m*(la*G+lc);
      for(int i=0;i<nd;i++){ ll H=divs[i]; if((H+A*m)%G) continue; ll c=(H+A*m)/G;
        i128 muG=(i128)b1*lc + Nn/H; if(muG%G) continue; check(A,m,b1,k,c,muG/G,ty); } }
    /* side c = m: G = 4 k b1 m - A, H = G a1 - m | b1 m (lc G + A la), H = -m mod G */
    ll G2 = 4*k*b1*m - A;
    if(G2>=1){ ll comp[3]={b1, m, lc*G2 + A*la}; divisors_of(comp,3);
      i128 Nn=(i128)b1*m*(lc*G2+A*la);
      for(int i=0;i<nd;i++){ ll H=divs[i]; if((H+m)%G2) continue; ll a1=(H+m)/G2;
        i128 muG=(i128)b1*A*la + Nn/H; if(muG%G2) continue; check(A,a1,b1,k,m,muG/G2,ty); } }
  }
  /* ---- Region Z: 2mu <= sigma, 2b1 <= rho, W = 4 mu k b1 <= Pa + Pc ---- */
  for(ll mu=1; 2*mu<=sigma; mu++) for(ll b1=1; 2*b1<=rho; b1++){
    ll Pa = A*(la*b1+mu), Pc = lc*b1+mu;
    for(ll k=1; 4*mu*k*b1 <= Pa+Pc; k++){
      ll W=4*mu*k*b1; i128 N=(i128)Pa*Pc; ll r=(ll)sqrtl((long double)N); while((i128)r*r>N) r--; while((i128)(r+1)*(r+1)<=N) r++;
      ll s1=((-Pc)%W+W)%W; if(s1==0) s1=W;
      for(ll d=s1; d<=r; d+=W) if(N%d==0){ i128 D2=N/d; if((D2+Pa)%W) continue; check(A,(d+Pc)/W,b1,k,(D2+Pa)/W,mu,ty); }
      ll s2=((-Pa)%W+W)%W; if(s2==0) s2=W;
      for(ll d=s2; d<=r; d+=W) if(N%d==0){ i128 D2=N/d; if((i128)d*d==N) continue; if((D2+Pc)%W) continue; check(A,(D2+Pc)/W,b1,k,(d+Pa)/W,mu,ty); }
    }
  }
  printf("DONE tau=%lld A=%lld type=%s hits=%ld\n",tau,A,ty==2?"II":"I",hits-h0); fflush(stdout);
}

int main(int argc,char**argv){
  if(argc<5){ fprintf(stderr,"usage: sunit_strip tau qa qb alpha_max [type 0=both,1,2] [alpha_min]\n"); return 1; }
  tau=atoll(argv[1]); qa=atoll(argv[2]); qb=atoll(argv[3]); int amax=atoi(argv[4]); int only=argc>5?atoi(argv[5]):0; int amin=argc>6?atoi(argv[6]):0;
  ll Amax=1; for(int i=0;i<amax;i++) Amax*=qa;
  SPF_N = 2*(Amax*tau+1) + Amax*tau + 4*tau*(Amax+1) + 1000;
  spf=malloc(sizeof(int)*SPF_N); for(ll i=0;i<SPF_N;i++) spf[i]=0;
  for(ll i=2;i<SPF_N;i++) if(!spf[i]) for(ll j=i;j<SPF_N;j+=i) if(!spf[j]) spf[j]=(int)i;
  ll A=1; for(int al=0; al<=amax; al++, A*=qa){ if(al<amin) continue;
    if(only!=1) run(A,2);
    if(only!=2) run(A,1);
  }
  fprintf(stderr,"candidates checked: %ld\n",cands);
  return 0;
}
