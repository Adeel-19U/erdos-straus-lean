// exact r_k(b): max residues mod b covered using each divisor d>1 of b at most k times, vs McNew-Setty bound b*sum B(k,w(d))/d
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define W 2
int N,k,M[64]; u64 cls[64][128][W]; int best, rem[65],K;
static int pc(const u64*a){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]);return s;}
void dfs(int j,int lo,const u64*cur){int c=pc(cur); if(c+rem[j]<=best)return; if(c==N){best=N;return;} if(j==k){best=c;return;}
  int st=(j>0&&M[j]==M[j-1])?lo:0;  // same modulus copies: nondecreasing class index (symmetry)
  int lim=M[j]; if(j==0) lim=1;
  for(int a=st;a<lim;a++){u64 nx[W];for(int i=0;i<W;i++)nx[i]=cur[i]|cls[j][a][i];dfs(j+1,a,nx);}}
long stir(int n,int kk){ if(n==0&&kk==0)return 1; if(n==0||kk==0)return 0; return kk*stir(n-1,kk)+stir(n-1,kk-1);}
long Bf(int r,int n){long s=0,p=1;for(int kk=1;kk<=n;kk++){p*=-r;s+=p*stir(n,kk);}return -s;}
int omega(int d){int w=0;for(int p=2;p<=d;p++)if(d%p==0){w++;while(d%p==0)d/=p;}return w;}
int main(int argc,char**argv){N=atoi(argv[1]);K=atoi(argv[2]);k=0;
  for(int d=N;d>1;d--)if(N%d==0)for(int t=0;t<K;t++)M[k++]=d;
  for(int j=0;j<k;j++)for(int a=0;a<M[j];a++){memset(cls[j][a],0,sizeof(cls[j][a]));for(int x=a;x<N;x+=M[j])cls[j][a][x>>6]|=1ULL<<(x&63);}
  rem[k]=0;for(int j=k-1;j>=0;j--)rem[j]=rem[j+1]+N/M[j];
  u64 z[W]={0};best=0;dfs(0,0,z);
  long b=0;for(int d=2;d<=N;d++)if(N%d==0)b+=Bf(K,omega(d))*(N/d);
  printf("b=%d k=%d exact r_k=%d  bound=%ld  %s\n",N,K,best,b,best>b?"VIOLATION":"ok");}
