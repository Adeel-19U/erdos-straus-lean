// Estimate size of a pruned certificate tree for "every odd n < B is deficient, or psi<1, or g<2".
// Node = odd n with its factorisation, primes increasing. Prune a subtree when an upper bound on psi over
// ALL extensions (exponents of current primes -> inf, plus as many next primes as fit) is < 1.
// Doubles: an estimate, not a certificate.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static u64 B; static int *pr, np; static double X[40]; static int depth;
static u64 nodes=0, pruned=0, leaves_checked=0;
static double psi_of(double*x,int k){ double P=1,S=0; for(int i=0;i<k;i++){P*=1+x[i];S+=x[i];} return P-1-S; }
static double upper(int k,int j,u64 n){ // x_i -> 1/(p_i-2) for current primes, add next primes while product fits
  double x[40]; for(int i=0;i<k;i++) x[i]=X[i]; int m=k; u64 rem=B/n;
  for(int t=j;t<np && pr[t]<=rem && m<40;t++){ x[m++]=1.0/(pr[t]-2); rem/=pr[t]; }
  return psi_of(x,m);
}
static void dfs(u64 n,int k,int j){
  nodes++;
  if (k>0 && upper(k,j,n) < 1.0){ pruned++; return; }   // whole subtree excluded by BFF I
  leaves_checked++;                                       // n itself needs an individual test
  for(int t=j;t<np;t++){ u64 p=pr[t]; if(n*p>=B) break; u64 pe=1; int e=0;
    while(n*pe*p<B){ pe*=p; e++; X[k]=1.0/(p-2); dfs(n*pe,k+1,t+1);} }
}
int main(int c,char**v){ B=strtoull(v[1],0,10); u64 M=B/3+2; char*s=calloc(M+1,1); pr=malloc(sizeof(int)*(M/2+10));
  for(u64 i=3;i<=M;i+=2) if(!s[i]){pr[np++]=i; for(u64 q=i*i;q<=M;q+=2*i) s[q]=1;}
  dfs(1,0,0); printf("B=%llu nodes %llu, pruned subtrees %llu, nodes needing a direct test %llu\n",B,nodes,pruned,leaves_checked); }
