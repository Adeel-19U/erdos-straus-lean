// Adversarial test of McNew-Setty Lemma 4.10 for (multi)sets of divisors of N:
// exact max covered (DFS over classes) vs  sum_{nonempty pairwise-coprime S} (-1)^{|S|+1} N/lcm(S).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64;
#define W 4
int N,k,M[24]; u64 cls[24][256][W]; int best, rem[25];
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int pc(const u64*a){int s=0;for(int i=0;i<W;i++)s+=__builtin_popcountll(a[i]);return s;}
void dfs(int j,const u64*cur){int c=pc(cur); if(c+rem[j]<=best)return; if(j==k){best=c;return;}
  int lim=(j==0)?1:M[j]; for(int a=0;a<lim;a++){u64 nx[W];for(int i=0;i<W;i++)nx[i]=cur[i]|cls[j][a][i];dfs(j+1,nx);}}
long bnd(int idx,int lcm,int sign){ // recursive over coprime subsets
  long s=0; for(int i=idx;i<k;i++) if(gcd(M[i],lcm)==1){int L=lcm*M[i]; s+=sign*(N/L); s+=bnd(i+1,L,-sign);} return s;}
int main(int argc,char**argv){
  int Ns[]={12,24,30,36,48,60,72,90,120,144,180,210,240};int nN=sizeof(Ns)/sizeof(int);
  srand(atoi(argv[1])); long tests=0,viol=0,tight=0;
  for(int it=0;it<atoi(argv[2]);it++){
    N=Ns[rand()%nN]; int D[64],nd=0; for(int d=2;d<=N;d++) if(N%d==0) D[nd++]=d;
    k=2+rand()%9; if(k>nd)k=nd; for(int j=0;j<k;j++){int c;int ok;do{c=D[rand()%nd];ok=1;for(int i=0;i<j;i++)if(M[i]==c)ok=0;}while(!ok);M[j]=c;}
    // sort descending for pruning
    for(int a=0;a<k;a++)for(int b=a+1;b<k;b++)if(M[b]>M[a]){int t=M[a];M[a]=M[b];M[b]=t;}
    double sp=1; for(int j=1;j<k;j++) sp*=M[j]; if(sp>3e7) continue;
    for(int j=0;j<k;j++)for(int a=0;a<M[j];a++){memset(cls[j][a],0,sizeof(cls[j][a]));for(int x=a;x<N;x+=M[j])cls[j][a][x>>6]|=1ULL<<(x&63);}
    rem[k]=0;for(int j=k-1;j>=0;j--)rem[j]=rem[j+1]+N/M[j]; if(rem[0]>N)rem[0]=N;
    u64 z[W]={0}; best=0; dfs(0,z);
    long b=bnd(0,1,1); tests++;
    if(best>b){viol++; printf("VIOLATION N=%d covered=%d bound=%ld moduli:",N,best,b); for(int j=0;j<k;j++)printf(" %d",M[j]); printf("\n");}
    if(best==b) tight++;
  }
  printf("tests=%ld violations=%ld tight=%ld\n",tests,viol,tight);
}
