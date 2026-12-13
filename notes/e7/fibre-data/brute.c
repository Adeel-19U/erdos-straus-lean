/* Brief 97 (E7). Independent check: minimum number of uncovered residues on Z_N using one class for each
 * divisor d>1 of N, by plain exhaustive search over translation-normalised class choices (no fibre lemma,
 * no bounds unless "prune" is given; the bound used then is |V| - sum of remaining max class counts).
 * Usage: brute N [prune [upper]]  (with upper: decide whether some choice leaves <= upper uncovered)                                                                                   */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXW 128
typedef struct { uint64_t w[MAXW]; } bs;
static int N,W,nd,D[64],off[64],best,prune,res[64],bres[64]; static bs *cls; static long long leaves;
static int pc(const bs*a){int c=0;for(int i=0;i<W;i++)c+=__builtin_popcountll(a->w[i]);return c;}
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int cap(const bs*U,int j){static int cnt[8192];memset(cnt,0,sizeof(int)*D[j]);int m=0;
  for(int x=0;x<N;x++)if(U->w[x/64]>>(x%64)&1){if(++cnt[x%D[j]]>m)m=cnt[x%D[j]];}return m;}
static void dfs(int i,const bs*U,int g){
  int u=pc(U);
  if(i==nd){leaves++;if(u<best){best=u;memcpy(bres,res,sizeof res);}return;}
  if(prune){int s=0;for(int j=i;j<nd;j++)s+=cap(U,j);if(u-s>=best)return;}
  int d=D[i],h=gcd(g,d),g2=g/gcd(g,d)*d;bs U2;
  for(int r=0;r<h;r++){res[i]=r;for(int k=0;k<W;k++)U2.w[k]=U->w[k]&~cls[off[i]+r].w[k];dfs(i+1,&U2,g2);}
}
int main(int argc,char**argv){
  N=atoi(argv[1]);prune=argc>2;int upper=argc>3?atoi(argv[3])+1:0;W=(N+63)/64;if(W>MAXW||N>8192){fprintf(stderr,"N too large\n");return 1;}
  for(int d=2;d<=N;d++)if(N%d==0)D[nd++]=d;
  int tot=0;for(int j=0;j<nd;j++){off[j]=tot;tot+=D[j];}
  cls=calloc(tot,sizeof(bs));
  for(int j=0;j<nd;j++)for(int x=0;x<N;x++)cls[off[j]+x%D[j]].w[x/64]|=1ULL<<(x%64);
  bs U;memset(&U,0,sizeof U);for(int x=0;x<N;x++)U.w[x/64]|=1ULL<<(x%64);
  best=upper?upper:N+1;dfs(0,&U,1);
  if(upper&&best>=upper){printf("brute minU(%d) >= %d (leaves %lld)\n",N,upper,leaves);return 0;}
  printf("brute minU(%d) = %d (leaves %lld%s); witness",N,best,leaves,prune?", with pruning":"");
  for(int j=0;j<nd;j++)printf(" %d:%d",bres[j],D[j]);printf("\n");
  return 0;
}
