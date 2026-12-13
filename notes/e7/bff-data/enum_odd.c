// Enumerate every odd n <= L with sigma(n) >= 2n; print n and its factorization "p^s".
// DFS over increasing odd primes. Exact 128-bit arithmetic.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 L; static int *pr; static int np;
static int fp[32], fs[32];
static u64 cnt=0;
static void out(u64 n,int k){ printf("%llu",n); for(int i=0;i<k;i++) printf(" %d^%d",fp[i],fs[i]); printf("\n"); cnt++; }
// n: current value, sig: sigma(n), k: depth, idx: next prime index
static void dfs(u64 n, u128 sig, int k, int idx){
  if (sig >= (u128)2*n) out(n,k);
  for(int j=idx;j<np;j++){
    u64 p=pr[j]; if ((u128)n*p > L) break;
    u64 pe=1; u128 sp=1; int e=0;
    while ((u128)n*pe*p <= L){ pe*=p; sp+=pe; e++; fp[k]=p; fs[k]=e; dfs(n*pe, sig*sp, k+1, j+1); }
  }
}
int main(int c,char**v){ L=strtoull(v[1],0,10);
  u64 M=L/3+1; char*s=calloc(M+1,1); pr=malloc(sizeof(int)*(M/2+10)); np=0;
  for(u64 i=3;i<=M;i+=2) if(!s[i]){ pr[np++]=i; for(u64 j=i*i;j<=M;j+=2*i) s[j]=1; }
  dfs(1,1,0,0); fprintf(stderr,"non-deficient odd n <= %llu: %llu\n",L,cnt); }
