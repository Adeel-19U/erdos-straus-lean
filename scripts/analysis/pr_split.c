/* pr_split.c -- witness classes containing eta(tau;T), sorted by their T-parts.        [computed]
 * eta(tau;T): the integer tau at every prime of T, 1 at every other prime (T odd primes, gcd(tau,T)=1).
 * Reduced witness class (gcd(a,b)=1 WLOG, notes/p-residues.md §2): a = A a1, b = B b1, A,B the T-parts.
 * Both types need e = 4k a1 b1 - 1 (eta = 1 at 2 and at every prime of a1 b1), and c e = a + b, so
 *      (K a1 - B)(K b1 - A) = A B + K c,   K = 4kc,   c(4k-1) <= A + B.
 * For each coprime pair (A,B) of T-smooth numbers <= L, every (k,c) and every factorisation D1 D2 = AB+Kc
 * with D1 = -B, D2 = -A (mod K) is tried (smaller factor <= sqrt), so the search is EXHAUSTIVE over all
 * witness classes whose T-parts are <= L; a1, b1 (hence ab) are unbounded.
 * T-condition: II: AB | tau + e;  I: AB | tau e + 1.  Every hit is re-checked directly.
 * usage: pr_split L  < lines "tau q1,q2,..."    prints one line per point: hits (A,B,a,b,e,type) or none. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll; typedef __int128 i128;
static int T[8], nt; static ll tau;
static ll sm[4096]; static int nsm;
static void gen(int i, ll v, ll L){ if(i==nt){ sm[nsm++]=v; return; } for(ll p=v; p<=L; p*=T[i]) gen(i+1,p,L); }
static ll gcdl(ll a, ll b){ while(b){ ll t=a%b; a=b; b=t; } return a; }
static int tfree(i128 x){ for(int i=0;i<nt;i++) if(x%T[i]==0) return 0; return 1; }
static void pr(i128 x){ char s[64]; int n=0; if(x==0){printf("0");return;} while(x){ s[n++]='0'+(int)(x%10); x/=10;} while(n) putchar(s[--n]); }
static int hits;
static void test(ll A, ll B, ll k, ll c, ll K, ll D1, ll D2){
  if((D1+B)%K || (D2+A)%K) return;
  i128 a1=(D1+B)/K, b1=(D2+A)/K; if(a1<1||b1<1) return;
  if(!tfree(a1)||!tfree(b1)) return;
  i128 a=(i128)A*a1, b=(i128)B*b1, e=4*(i128)k*a1*b1-1;
  if((a+b)%e) { fprintf(stderr,"identity fail\n"); exit(1); }
  if(gcdl((ll)(a%1000000007),1)==0){}
  i128 AB=(i128)A*B; int ty=0;
  if(((i128)tau+e)%AB==0) ty=2; else if(((i128)tau%AB*(e%AB)+1)%AB==0) ty=1;
  if(!ty) return;
  /* direct check of the class: eta = -e (II) / eta e = -1 (I) mod 4ab, e | a+b */
  i128 m=4*a*b, tp=1; for(int i=0;i<nt;i++) while(m%T[i]==0){ m/=T[i]; tp*=T[i]; }
  int ok = (a+b)%e==0 && (e+1)%m==0 && (ty==2 ? ((i128)tau+e)%tp==0 : ((i128)tau%tp*(e%tp)+1)%tp==0);
  if(!ok){ fprintf(stderr,"direct check failed\n"); exit(1); }
  hits++; if(hits<=6){ printf(" [%s A=%lld B=%lld a=",ty==2?"II":"I",A,B); pr(a); printf(" b="); pr(b); printf(" e="); pr(e); printf(" ab="); pr(a*b); printf("]"); }
}
int main(int argc,char**argv){
  ll L=atoll(argv[1]); int onlysplit = argc>2 && atoi(argv[2]);
  char line[512], ts[256];
  while(fgets(line,sizeof line,stdin)){
    if(sscanf(line,"%lld %255s",&tau,ts)!=2) continue;
    nt=0; char cp[256]; strcpy(cp,ts); for(char*t=strtok(cp,",");t;t=strtok(NULL,",")) T[nt++]=atoi(t);
    nsm=0; gen(0,1,L);
    hits=0; long npairs=0;
    printf("%lld %s L=%lld:",tau,ts,L);
    for(int i=0;i<nsm;i++) for(int j=0;j<nsm;j++){
      ll A=sm[i], B=sm[j]; if(A>B) continue; if(gcdl(A,B)!=1) continue; if(A==1&&B==1) continue;
      if(onlysplit && A==1) continue;
      npairs++;
      for(ll c=1; c*3<=A+B; c++) for(ll k=1; c*(4*k-1)<=A+B; k++){
        ll K=4*k*c; ll N=A*B+K*c; ll r=(ll)sqrtl((long double)N); while(r*r>N) r--; while((r+1)*(r+1)<=N) r++;
        /* smaller factor d <= r: either d = D1 (= -B mod K) or d = D2 (= -A mod K) */
        ll s1=((-B)%K+K)%K; if(s1==0) s1=K;
        for(ll d=s1; d<=r; d+=K) if(N%d==0) test(A,B,k,c,K,d,N/d);
        ll s2=((-A)%K+K)%K; if(s2==0) s2=K;
        for(ll d=s2; d<=r; d+=K) if(N%d==0 && N/d!=d) test(A,B,k,c,K,N/d,d);
      }
    }
    printf(" pairs=%ld hits=%d\n",npairs,hits); fflush(stdout);
  }
  return 0;
}
