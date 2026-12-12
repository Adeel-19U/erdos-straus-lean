// Bounded (non-exhaustive) level-1 search for the points (u at p, 1 elsewhere): a cross-check of the
// exact enumeration in frontier_tree.c, written directly from the family conditions.
// usage: frontier_level1_bounded p X Y   (small pairs up to X for p in the pair, Y otherwise)
// Level-1 centers for T=1 points xi(u) = (u at p, 1 elsewhere): which nonresidues u mod p lie in a
// family class with v_p(modulus) = 1. Search guide.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef unsigned long long ull;
static ll md(ll a, ll m){ a%=m; return a<0?a+m:a; }
static ll inv(ll a, ll m){ ll t=0,nt=1,r=m,nr=md(a,m); while(nr){ll q=r/nr,x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;} if(r!=1) return -1; return md(t,m);}
static ll gcdl(ll a, ll b){ while(b){ll t=a%b;a=b;b=t;} return a;}
ll p; char hit[8][100000]; // family index
const char*NM[8]={"I1","I2","I3","I4","II1","II2","II3",""};
static void mark(int f, ll u){ hit[f][md(u,p)]=1; }
// divisors by trial division
static int divs(ll n, ll*out){ int k=0; for(ll d=1; d*d<=n; d++) if(n%d==0){ out[k++]=d; if(d*d!=n) out[k++]=n/d; } return k; }
int main(int c,char**v){ p=atoll(v[1]); ll X=atoll(v[2]); ll Y=atoll(v[3]); static ll D[100000];
 // case A families: small pair (x,y) with v_p(xy)=1, xy <= X
 for(ll x=1;x<=X;x++) for(ll y=1;x*y<=X;y++){ ll xy=x*y; if(xy%p || (xy/p)%p==0) continue; ll mp=4*xy/p; // p-free part of modulus
   // II1, I4: e | x+y, gcd(e,4xy)=1, e ≡ -1 mod mp
   int k=divs(x+y,D); for(int i=0;i<k;i++){ ll e=D[i]; if(gcdl(e,4*xy)!=1) continue; if(md(e+1,mp)) continue; mark(4,-e); mark(3,-inv(e,p)); }
   // I1 (a,d)=(x,y): f | 4a²d+1, f ≡ -1 mod mp
   ll N=4*x*x*y+1; k=divs(N,D); for(int i=0;i<k;i++){ ll f=D[i]; if(md(f+1,mp)==0) mark(0,-f); }
   // II3 A: e | 1+4a²d, e ≡ -1 mod mp, gcd(e,4ad)=1, center -e
   for(int i=0;i<k;i++){ ll e=D[i]; if(md(e+1,mp)==0 && gcdl(e,4*xy)==1) mark(6,-e); }
   // I2 A (a,c)=(x,y): f | a+c, f≡-1 mod mp, gcd(f,4ac)=1, center -f
   k=divs(x+y,D); for(int i=0;i<k;i++){ ll f=D[i]; if(md(f+1,mp)==0 && gcdl(f,4*xy)==1) mark(1,-f); }
   // I3 A (c,d)=(x,y): f | 1+4c²d, f ≡ -1 mod mp, center -f
   N=4*x*x*y+1; k=divs(N,D); for(int i=0;i<k;i++){ ll f=D[i]; if(md(f+1,mp)==0 && gcdl(f,4*xy)==1) mark(2,-f); }
 }
 // case B: large parameter = p·g. II2/II3B: (a,d): g | 1+4a²d, pg ≡ -1 mod 4ad, center -4a²d.
 // I2B: (a,c): g | a+c, pg ≡ -1 mod 4ac, center -c/a.  I3B: (c,d): g | 1+4c²d, pg ≡ -1 mod 4cd, centers ±sqrt(-4c²d)
 for(ll x=1;x<=Y;x++) for(ll y=1;x*y<=Y;y++){ ll m=4*x*y; if(x%p==0||y%p==0) continue; ll ip=inv(p,m); if(ip<0) continue; ll g0=md(-ip,m); // pg ≡ -1 => g ≡ g0 mod m
   ll N=4*x*x*y+1; // g | N, g ≡ g0 mod m
   for(ll g=g0; g<=N; g+=m){ if(g==0) continue; if(N%g==0 && g%p){ mark(5,-4*x*x*y); mark(6,-4*x*x*y);
       // I3B: u² ≡ -4x²y mod p
       ll t=md(-4*x*x*y,p); for(ll r=1;r<p;r++) if(r*r%p==t){ mark(2,r);} } }
   ll S=x+y; for(ll g=g0; g<=S; g+=m){ if(g==0) continue; if(S%g==0 && g%p) mark(1, -md(y,p)*inv(x,p)); }
 }
 int tot=0; char any[100000]={0};
 for(int f=0;f<7;f++){ int n=0; for(ll u=1;u<p;u++) if(hit[f][u]){ n++; any[u]=1;} printf("%s:%d ",NM[f],n); }
 printf("\np=%lld: uncovered nonresidues:",p); for(ll u=1;u<p;u++){ ll r=1,b=u,e=(p-1)/2; while(e){if(e&1)r=r*b%p;b=b*b%p;e>>=1;} if(r!=1 && !any[u]) printf(" %lld",u);} printf("\n");
 // sanity: residues hit?
 for(ll u=1;u<p;u++){ ll r=1,b=u,e=(p-1)/2; while(e){if(e&1)r=r*b%p;b=b*b%p;e>>=1;} if(r==1 && any[u]) printf("RESIDUE HIT %lld\n",u);} }
