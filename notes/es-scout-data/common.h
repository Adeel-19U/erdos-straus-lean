#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef __uint128_t u128;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<12;i++){u64 x=powmod(sp[i],d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}
 return 1;}
static int *PR; static int NPR;
static void sieve(int lim){char*c=calloc(lim+1,1);PR=malloc(sizeof(int)*(lim/2+10));NPR=0;for(int i=2;i<=lim;i++){if(!c[i]){PR[NPR++]=i;for(long j=(long)i*i;j<=lim;j+=i)c[j]=1;}}free(c);}
/* factor n by trial division with PR; returns count; requires sqrt(n) <= last prime or cofactor prime */
static int factor(u64 n,u64*q,int*a){int k=0;for(int i=0;i<NPR;i++){u64 p=PR[i];if(p*p>n)break;if(n%p==0){int c=0;while(n%p==0){n/=p;c++;}q[k]=p;a[k]=c;k++;}}
 if(n>1){ if((u64)PR[NPR-1]*PR[NPR-1]<n && !isprime64(n)){fprintf(stderr,"factor fail %llu\n",n);exit(1);} q[k]=n;a[k]=1;k++;} return k;}
static int legendre(u64 a,u64 e){a%=e;if(a==0)return 0;u64 r=powmod(a,(e-1)/2,e);return r==1?1:-1;}
static int hardclass(u64 p){int r=p%840;return r==1||r==121||r==169||r==289||r==361||r==529;}
/* count divisors d of N (given factorisation) with d == -1 mod e */
static int cnt_div_m1(u64*q,int*a,int k,u64 e){ /* enumerate residues */
 static u64 res[1<<16]; int n=1; res[0]=1%e;
 for(int i=0;i<k;i++){int n0=n;u64 qq=q[i]%e,pw=1;for(int j=1;j<=a[i];j++){pw=mulmod(pw,qq,e);for(int t=0;t<n0;t++)res[n++]=mulmod(res[t],pw,e);}}
 int c=0;for(int t=0;t<n;t++)if(res[t]==e-1)c++;return c;}
