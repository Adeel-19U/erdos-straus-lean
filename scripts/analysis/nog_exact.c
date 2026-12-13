/* nog_exact.c -- Brief 75: every G hit of one prime p, exactly, without searching over l.  [computed]
 *
 * A G hit is (l, type, k, a, e): l >= 5 prime, k in {1,2,3,6}, a | k, a' = k/a, e = -1 (mod 4k),
 * e | a + a'l, and l | p + e (type II) or l | pe + 1 (type I). Put c = (a + a'l)/e. Then
 *   type II: c(p + e) = cp + a + a'l, so l | cp + a;      type I: c(pe + 1) = p(a + a'l) + c, so l | ap + c.
 * Every hit has l <= 13p (notes/g-share.md section 3), so e*c = a + a'l <= 78p + 6. With B = ceil(sqrt(19.5p)) + 2,
 * EB = 4B + 3, (EB+1)(B+1) > 78p + 6, hence e <= EB or c <= B. So all hits are found by factoring
 *   p + e, ep + 1 (e = 3 mod 4, e <= EB)   and   cp + a, ap + c (c <= B, a in {1,2,3,6})
 * completely (sieve by all primes q <= sqrt of the largest number, the cofactor is then 1 or prime).
 * Hits from the c-side with e <= EB are dropped (already found on the e-side), so each hit is counted once.
 * Output per p: p, hits, distinct l, least l, largest l, hits of type II, of type I, hits with l <= sqrt p, with l > sqrt p; -v lists every hit.
 * Build: gcc -O3 -march=native -o nog_exact nog_exact.c -lm    Usage: nog_exact [-v] p1 p2 ...  (or primes on stdin) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static int *sp; static long nsp=0, spcap=0;
static void ensure_primes(u64 Q){ if((u64)spcap>=Q) return; free(sp); unsigned char*c=calloc(Q+1,1); sp=malloc(sizeof(int)*(Q/2+16)); nsp=0;
  for(u64 i=2;i<=Q;i++){ if(c[i])continue; sp[nsp++]=(int)i; for(u64 j=i*i;j<=Q;j+=i)c[j]=1; } free(c); spcap=Q; }
static u64 invm(u64 a,u64 m){ long long g=m,x=0,x1=1,aa=a%m; while(aa){long long q=g/aa,t=g-q*aa;g=aa;aa=t;t=x-q*x1;x=x1;x1=t;} return (u64)(((x%(long long)m)+(long long)m)%(long long)m); }
static const int KS[4]={1,2,3,6};
static u64 P; static int verbose=0; static u64 EB,CB;
static long hits,hII,hI,hmid,hbig; static u64 lmin,lmax;
/* distinct l: small hash set */
static u64 *hs; static u64 hcap; static long ndist;
static void addl(u64 l){ u64 h=(l*0x9E3779B97F4A7C15ULL)&(hcap-1); while(hs[h]){ if(hs[h]==l) return; h=(h+1)&(hcap-1);} hs[h]=l; ndist++; }
static void hit(u64 l,int t,int k,int a,u64 e){ hits++; if(t==2)hII++; else hI++; if(l>P)hbig++; else if((u128)l*l>P)hmid++; if(l<lmin)lmin=l; if(l>lmax)lmax=l; addl(l);
  if(verbose) printf("  hit l=%llu %s k=%d a=%d e=%llu\n",l,t==2?"II":"I",k,a,e); }
/* check a prime l >= 5 dividing a number of family f (0: p+e, 1: ep+1, 2: cp+a, 3: ap+c), parameter s (e or c), a0 */
static void check(u64 l,int f,u64 s,int a0){
  if(l<5) return;
  if(f<=1){ u64 e=s; for(int ki=0;ki<4;ki++){ int k=KS[ki]; if((e+1)%(4*k))continue;
      for(int a=1;a<=k;a++){ if(k%a)continue; int ap=k/a; if(((u128)ap*l+a)%e==0) hit(l,f==0?2:1,k,a,e); } } return; }
  u64 c=s; int a=a0; for(int ki=0;ki<4;ki++){ int k=KS[ki]; if(k%a)continue; int ap=k/a; u128 N=(u128)ap*l+a; if(N%c)continue;
    u128 e=N/c; if(e<=EB) continue; if((e+1)%(4*k))continue;
    if(f==2){ if(((u128)P+e)%l==0) hit(l,2,k,a,(u64)e); }
    else { if(((u128)P*e+1)%l==0) hit(l,1,k,a,(u64)e); } }
}
/* sequence x_i = A*i + C (i = 1..n), family f, parameter s(i) = sm*i + sc, a0 */
static u64 *rem;
static void run_seq(u64 A,long long C,u64 n,int f,u64 sm,u64 sc,int a0){
  u64 Cm; for(u64 i=1;i<=n;i++) rem[i]=A*i+(u64)C;   /* < 2^64 for p < 2e12 */
  u64 xmax=A*n+(u64)C; u64 Q=(u64)sqrtl((long double)xmax)+1;
  for(long j=0;j<nsp&&(u64)sp[j]<=Q;j++){ u64 q=sp[j]; u64 g=A%q, i0;
    Cm=(u64)(((C%(long long)q)+(long long)q)%(long long)q);
    if(g==0){ if(Cm) continue; i0=1; }
    else { u64 t=(q-Cm)%q; i0=(u64)((u128)t*invm(g,q)%q); if(i0==0) i0=q; }
    u64 stp=(g==0)?1:q;
    for(u64 i=i0;i<=n;i+=stp){ if(rem[i]%q) { fprintf(stderr,"sieve bug\n"); exit(3);} while(rem[i]%q==0) rem[i]/=q; check(q,f,sm*i+sc,a0); } }
  for(u64 i=1;i<=n;i++) if(rem[i]>1) check(rem[i],f,sm*i+sc,a0);
}
static void one(u64 p){ P=p; u64 B=(u64)ceil(sqrt(19.5*(double)p))+2; CB=B; EB=4*B+3;
  u64 Q=(u64)sqrtl((long double)(EB*p+1))+2; u64 Q2=(u64)sqrtl((long double)(B*p+6))+2; if(Q2>Q)Q=Q2; ensure_primes(Q);
  rem=realloc(rem,sizeof(u64)*(B+2));
  hits=hII=hI=hmid=hbig=0; lmin=~0ULL; lmax=0; hcap=1; while(hcap<64*B+1024) hcap<<=1; hs=calloc(hcap,8); ndist=0;
  /* e = 4i - 1, i = 1..B+1  (e = 3, 7, ..., 4B+3 = EB) */
  run_seq(4,(long long)p-1,B+1,0,4,(u64)-1,0);          /* p + e = 4i + (p-1) */
  run_seq(4*p,1-(long long)p,B+1,1,4,(u64)-1,0);         /* ep + 1 = 4p i - p + 1 */
  for(int a=1;a<=6;a++){ if(6%a)continue;
    run_seq(p,(long long)a,B,2,1,0,a);                     /* cp + a */
    run_seq(1,(long long)a*p,B,3,1,0,a); }            /* ap + c */
  printf("%llu\t%ld\t%ld\t%llu\t%llu\t%ld\t%ld\t%ld\t%ld\n",p,hits,ndist,hits?lmin:0,lmax,hII,hI,hits-hmid-hbig,hmid+hbig); fflush(stdout); free(hs);
}
int main(int argc,char**argv){ int i=1; if(argc>1&&!strcmp(argv[1],"-v")){verbose=1;i++;}
  printf("p\thits\tdistinct_l\tleast_l\tlargest_l\thitsII\thitsI\thits_l_le_sqrtp\thits_l_gt_sqrtp\n");
  if(i<argc){ for(;i<argc;i++) one(strtoull(argv[i],0,10)); }
  else { u64 p; while(scanf("%llu",&p)==1) one(p); }
  return 0; }
