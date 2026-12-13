/* Brief 97 (E7). Exact minimum number of uncovered residues on Z_N, N = p*M, p prime, p does not divide M,
 * using one residue class for each divisor d > 1 of N (distinct moduli; using every divisor is optimal since
 * covering more never hurts). Method: the p-fibre decomposition (notes/e7/fibre.md, Lemma 2):
 *   minU(N) = min over classes for the divisors d>1 of M (giving U subset of Z_M) of F(U),
 *   F(U)    = min over partitions of E = {e | M, e > 1} into at most p-1 blocks of
 *             sum_blocks G(U, block) + (p-1-#blocks)*|U|,
 *   G(U,S)  = min over classes for the moduli in S of |U minus their union|.
 * (The modulus p itself covers one whole fibre; each modulus p*e lives in exactly one fibre.)
 * Search: DFS over the M-level classes (translation-normalised), with the bound of Lemma 3; exact F at leaves.
 * Computed result, not a proof. Usage: fibre N p [upper] [certfile]
 *   upper: search only for values <= upper (prints "min >= upper+1" if none).                       */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXW 8
#define MAXD 64
typedef struct { uint64_t w[MAXW]; } bs;
static int N, p, M, W, nd, D[MAXD], off[MAXD], f;
static bs *cls;                 /* cls[off[j]+r] = {x in Z_M : x = r mod D[j]} */
static int best, bestres[MAXD], res[MAXD];
static long long leaves, pruned, fexact;
static FILE *cert;
static int pc(const bs *a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static void andnot(bs *o,const bs *a,const bs *b){for(int i=0;i<W;i++)o->w[i]=a->w[i]&~b->w[i];}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
/* capacities c_j(U) = max_r |U cap (r mod D[j])| for all j */
static void caps(const bs *U,int *c){
  static int cnt[MAXD][1024];
  for(int j=0;j<nd;j++)memset(cnt[j],0,sizeof(int)*D[j]);
  for(int i=0;i<W;i++){uint64_t x=U->w[i];while(x){int b=__builtin_ctzll(x);x&=x-1;int u=64*i+b;
    for(int j=0;j<nd;j++)cnt[j][u%D[j]]++;}}
  for(int j=0;j<nd;j++){int m=0;for(int r=0;r<D[j];r++)if(cnt[j][r]>m)m=cnt[j][r];c[j]=m;}
}
/* G(U,S) by DFS over the moduli of S (indices idx[0..k-1], sorted by capacity desc) */
static int gbest, gk, gidx[MAXD], gcap[MAXD];
static void gdfs(const bs *V,int t,int rem){
  int v=pc(V);
  if(v-rem>=gbest)return;
  if(t==gk){gbest=v;return;}
  int j=gidx[t],any=0; bs V2;
  for(int r=0;r<D[j];r++){andnot(&V2,V,&cls[off[j]+r]); if(pc(&V2)<v){any=1;gdfs(&V2,t+1,rem-gcap[t]);}}
  if(!any)gdfs(V,t+1,rem-gcap[t]);
}
static int G(const bs *U,int mask,const int *c){
  gk=0;for(int j=0;j<nd;j++)if(mask>>j&1)gidx[gk++]=j;
  for(int a=0;a<gk;a++)for(int b=a+1;b<gk;b++)if(c[gidx[b]]>c[gidx[a]]){int t=gidx[a];gidx[a]=gidx[b];gidx[b]=t;}
  int rem=0;for(int a=0;a<gk;a++){gcap[a]=c[gidx[a]];rem+=gcap[a];}
  gbest=pc(U)+1; gdfs(U,0,rem); return gbest;
}
/* exact F(U): partitions of {0..nd-1} into exactly min(nd,f) blocks (splitting never hurts, Lemma 2(c)) */
static int Gm[1<<16], blk[MAXD], nblk, nbt, Fbest, uu, remc[MAXD+1]; static const int *cc; static const bs *UU;
/* element i joins an existing block or opens a new one; exactly nbt blocks at the end.
   Joining e lowers the cost by at most c_e, opening costs u - c_e >= -c_e: so cost - remc[i] is a lower bound. */
static void part(int i,int cost){
  if(cost-remc[i]>=Fbest)return;
  if(i==nd){ if(nblk==nbt)Fbest=cost; return; }
  if(nd-i>nbt-nblk) for(int b=0;b<nblk;b++){int old=blk[b],nw=old|1<<i;
    if(Gm[nw]<0)Gm[nw]=G(UU,nw,cc);
    blk[b]=nw; part(i+1,cost-Gm[old]+Gm[nw]); blk[b]=old; }
  if(nblk<nbt){ blk[nblk++]=1<<i; if(Gm[1<<i]<0)Gm[1<<i]=uu-cc[i];
    part(i+1,cost+Gm[1<<i]); nblk--; }
}
static int F(const bs *U,const int *c,int bnd,char *how){
  int u=pc(U),s=0; for(int j=0;j<nd;j++)s+=c[j];
  int lb0=f*u-s;
  if(nd<=f){strcpy(how,"S");return lb0;}
  if(lb0>=bnd){strcpy(how,"B");return lb0;}
  fexact++; strcpy(how,"P");
  memset(Gm,-1,sizeof(int)*(1<<nd)); Gm[0]=0; uu=u; cc=c; UU=U;
  Fbest=bnd; nblk=0; nbt=nd<f?nd:f;
  remc[nd]=0; for(int j=nd-1;j>=0;j--)remc[j]=remc[j+1]+c[j];
  part(0,(f-nbt)*u);   /* empty fibres contribute u each */
  return Fbest;
}
static void dfs(int i,const bs *U,int g){
  int c[MAXD]; caps(U,c);
  int u=pc(U),sA=0,sE=0; for(int j=0;j<nd;j++){sE+=c[j]; if(j>=i)sA+=c[j];}
  int lb=(p-1)*u-p*sA-sE;            /* Lemma 3 */
  if(lb>=best){pruned++; if(cert){fprintf(cert,"P");for(int t=0;t<i;t++)fprintf(cert," %d",res[t]);fprintf(cert," | %d\n",lb);} return;}
  if(i==nd){ leaves++; char how[4]; int v=F(U,c,best,how);
    if(cert){fprintf(cert,"L");for(int t=0;t<nd;t++)fprintf(cert," %d",res[t]);fprintf(cert," | %s %d\n",how,v);}
    if(v<best){best=v;memcpy(bestres,res,sizeof(int)*nd);
      fprintf(stderr,"  new best %d (|U|=%d)\n",v,u);} return; }
  int d=D[i],h=gcd(g,d),g2=g/gcd(g,d)*d; bs U2;
  for(int r=0;r<h;r++){res[i]=r;andnot(&U2,U,&cls[off[i]+r]);dfs(i+1,&U2,g2);}
}
int main(int argc,char**argv){
  if(argc<3){fprintf(stderr,"usage: fibre N p [upper] [certfile]\n");return 1;}
  N=atoi(argv[1]);p=atoi(argv[2]);
  if(N%p!=0||(N/p)%p==0){fprintf(stderr,"need p || N\n");return 1;}
  M=N/p;W=(M+63)/64; f=p-1; if(W>MAXW)return 1;
  for(int d=2;d<=M;d++)if(M%d==0)D[nd++]=d;
  int tot=0;for(int j=0;j<nd;j++){off[j]=tot;tot+=D[j];}
  cls=calloc(tot,sizeof(bs));
  for(int j=0;j<nd;j++)for(int x=0;x<M;x++)cls[off[j]+x%D[j]].w[x/64]|=1ULL<<(x%64);
  best=(argc>3)?atoi(argv[3])+1:N+1;
  int upper=best;
  if(argc>4)cert=fopen(argv[4],"w");
  if(cert)fprintf(cert,"# fibre N=%d p=%d M=%d moduli(d|M,d>1):",N,p,M),({for(int j=0;j<nd;j++)fprintf(cert," %d",D[j]);}),fprintf(cert,"\n");
  bs U; memset(&U,0,sizeof U); for(int x=0;x<M;x++)U.w[x/64]|=1ULL<<(x%64);
  dfs(0,&U,1);
  printf("N=%d p=%d M=%d: leaves %lld, pruned nodes %lld, exact-F calls %lld\n",N,p,M,leaves,pruned,fexact);
  if(best<upper){printf("minU(%d) = %d ; witness classes for d|%d:",N,best,M);
    for(int j=0;j<nd;j++)printf(" %d:%d",bestres[j],D[j]);printf("\n");}
  else printf("minU(%d) >= %d (no configuration with <= %d uncovered)\n",N,upper,upper-1);
  if(cert)fclose(cert);
  return 0;
}
