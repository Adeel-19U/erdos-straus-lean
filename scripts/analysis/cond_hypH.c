/* cond_hypH.c -- Brief 31, illustration of Proposition 3 (conditional on Schinzel's Hypothesis H). [computed]
 * E = {3,7,11}, Q = 2^4 3^2 5 7^2 11^2.  Search t >= 1 with p = 1 + Q t prime and every cofactor
 *   (p+e)/(1+e)  and  (e p+1)/(1+e)   (e in E)   prime.
 * Proposition 3 says such p has no Type I or Type II witness with e in E; check it with least_witness.
 * Usage: cond_hypH tmax count */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
  u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n); if(x==1||x==n-1)continue; int ok=0;
    for(int r=1;r<s;r++){x=mulmod(x,x,n); if(x==n-1){ok=1;break;}} if(!ok)return 0;} return 1;}
int main(int argc,char**argv){ u64 tmax=strtoull(argv[1],0,10); int want=atoi(argv[2]);
  const u64 Q=16ULL*9*5*49*121; const u64 E[3]={3,7,11}; int found=0;
  for(u64 t=1;t<=tmax&&found<want;t++){ u64 p=1+Q*t; int ok=1;
    for(int i=0;i<3&&ok;i++){u64 e=E[i]; if((p+e)%(1+e)||!isprime64((p+e)/(1+e)))ok=0;
      else if(((u128)e*p+1)%(1+e)||!isprime64((u64)(((u128)e*p+1)/(1+e))))ok=0;}
    if(ok&&isprime64(p)){printf("%llu\n",p);found++;}}
  return 0;}
