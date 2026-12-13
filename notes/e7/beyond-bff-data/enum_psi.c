// Brief 127: every odd n in [LO, L] with sigma(n) >= 2n and BFF I value psi(n) >= 1 - 1e-9 (long double).
// psi(n) = prod(1+x_i) - 1 - sum x_i, x_i = a/(p^s - a), a = (p^s-1)/(p-1); x_i < 1/(p_i - 2).
// Range prune (sound): psi is increasing in every x and adding a prime adds a factor (1+x) and a term x with
// d psi/dx = prod_{others}(1+x) - 1 >= 0. So at node n, all extensions using primes >= p have
// psi <= the value obtained by appending x = 1/(q-2) for q = p, p+2, p+4, ... while their product <= L/n
// (consecutive odd numbers are <= the actual primes). If that bound < 1 - 1e-9, the loop stops (the bound is
// non-increasing in p). Abort if the prime table is exhausted without a prune. Output re-tested exactly.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long double ld;
static u64 L, LO; static int *pr; static int np; static int fp[32], fs[32]; static u64 cnt=0, nd=0;
static ld xof(int p,int s){ ld pe=1; for(int e=0;e<s;e++) pe*=p; ld a=(pe-1)/(p-1); return a/(pe-a); }
static void dfs(u64 n, u128 sig, int k, int idx, ld P, ld S){
  if (n >= LO && sig >= (u128)2*n){ nd++;
    if (P-1-S >= 1-1e-9L){ printf("%llu",n); for(int i=0;i<k;i++) printf(" %d^%d",fp[i],fs[i]); printf("\n"); cnt++; } }
  for(int j=idx;;j++){
    if (j>=np){ fprintf(stderr,"prime table exhausted at n=%llu\n",n); exit(1); }
    u64 p=pr[j]; if ((u128)n*p > L) break;
    // optimistic completion from p
    ld P2=P, S2=S; u128 m=n; u64 q=p;
    while (m*q <= L){ ld x=1.0L/(q-2); P2*=1+x; S2+=x; m*=q; q+=2; }
    if (P2-1-S2 < 1-1e-9L) break;
    u64 pe=1; u128 sp=1; int e=0;
    while ((u128)n*pe*p <= L){ pe*=p; sp+=pe; e++; fp[k]=p; fs[k]=e; ld x=xof(p,e);
      dfs(n*pe, sig*sp, k+1, j+1, P*(1+x), S+x); }
  }
}
int main(int c,char**v){ LO=strtoull(v[1],0,10); L=strtoull(v[2],0,10); u64 M=strtoull(v[3],0,10);
  char*s=calloc(M+1,1); pr=malloc(sizeof(int)*(M/2+10)); np=0;
  for(u64 i=3;i<=M;i+=2) if(!s[i]){ pr[np++]=i; for(u64 j=i*i;j<=M;j+=2*i) s[j]=1; }
  dfs(1,1,0,0,1,0); fprintf(stderr,"[%llu,%llu]: sigma>=2n and psi>=1-1e-9: %llu (all such n, none skipped)\n",LO,L,cnt); }
