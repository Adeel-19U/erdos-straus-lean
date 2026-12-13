// As treesize.c, but (a) one check prunes ALL siblings q >= q0 at a level (bound is monotone in q0),
// (b) extension primes replaced by consecutive odd numbers >= next candidate (valid upper bound, no primality),
// (c) branching over odd q (not primes); composite q are skipped only through the range prune (counted).
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static u64 B; static double X[64];
static u64 checks=0, direct=0;
static double ub(int k,u64 q0,u64 n){ double P=1,S=0; for(int i=0;i<k;i++){P*=1+X[i];S+=X[i];}
  u64 rem=B/n; for(u64 q=q0; q<=rem; q+=2){ double x=1.0/(q-2); P*=1+x; S+=x; rem/=q; } return P-1-S; }
static int isprime(u64 q){ if(q<2) return 0; for(u64 d=3; d*d<=q; d+=2) if(q%d==0) return 0; return 1; }
static void dfs(u64 n,int k,u64 qmin){
  direct++;                                   // n itself gets a direct test (deficient / psi / g)
  for(u64 q=qmin; n*q<B; q+=2){
    checks++; if (ub(k,q,n) < 1.0) break;     // all children with first new prime >= q excluded
    if(!isprime(q)) continue;
    u64 pe=1; while(n*pe*q<B){ pe*=q; X[k]=1.0/(q-2); dfs(n*pe,k+1,q+2);} }
}
int main(int c,char**v){ B=strtoull(v[1],0,10); dfs(1,0,3);
  printf("B=%llu: range checks %llu, direct n-tests %llu\n",B,checks,direct); }
