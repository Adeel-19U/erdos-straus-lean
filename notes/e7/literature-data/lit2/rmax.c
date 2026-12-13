// exact r(N): max residues of Z_N covered by one class per divisor d>1 of N (all divisors used; extra classes never hurt)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define W 4
int N,nd,D[64]; u64 cls[64][256][W]; int best;
static int pc(const u64*a){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]);return s;}
// upper bound: current covered + sum of N/d for remaining
int rem[65];
void dfs(int k,const u64*cur){
  int c=pc(cur);
  if(c+rem[k]<=best)return;
  if(k==nd){best=c;return;}
  int lim=D[k]; if(k==0) lim=1; // translation symmetry: fix class of first (largest) modulus to 0
  for(int a=0;a<lim;a++){u64 nx[W];for(int i=0;i<W;i++)nx[i]=cur[i]|cls[k][a][i];dfs(k+1,nx);}
}
int main(int argc,char**argv){
  N=atoi(argv[1]); nd=0;
  for(int d=N;d>1;d--) if(N%d==0) D[nd++]=d; // largest first
  for(int k=0;k<nd;k++)for(int a=0;a<D[k];a++){memset(cls[k][a],0,sizeof(cls[k][a]));for(int x=a;x<N;x+=D[k])cls[k][a][x>>6]|=1ULL<<(x&63);}
  rem[nd]=0;for(int k=nd-1;k>=0;k--)rem[k]=rem[k+1]+N/D[k];
  u64 z[W]={0}; best=0; dfs(0,z);
  printf("N=%d r(N)=%d min_uncovered=%d\n",N,best,N-best);
}
