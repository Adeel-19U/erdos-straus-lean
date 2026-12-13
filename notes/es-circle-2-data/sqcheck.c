/* Brief 119: perfect squares n = s^2 have no Type II witness (n+e = 4abc, e | a+b) and no Type I witness
   (en+1 = 4abc, e | a+b).  Exhaustive for 3 <= s <= SMAX odd and even, Type II all e (e <= (n+4)/3 is forced),
   Type I e <= EMAX.  Prints counts (expected 0). */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static long pairs(u64 N,u64 e){ long c=0; for(u64 a=1;a<=N;a++){ if(N%a) continue; u64 M=N/a;
   for(u64 b=1;b*b<=M;b++){ if(M%b) continue; if((a+b)%e==0) c++; u64 b2=M/b; if(b2!=b && (a+b2)%e==0) c++; } } return c; }
int main(int argc,char**argv){ int S=atoi(argv[1]); u64 EM=atoll(argv[2]); long t2=0,t1=0,cases=0;
  for(u64 s=2;s<=(u64)S;s++){ u64 n=s*s;
    for(u64 e=1;3*e<=n+4;e++) if((n+e)%4==0){ t2+=pairs((n+e)/4,e); cases++; }
    for(u64 e=1;e<=EM;e++) if((e*n+1)%4==0){ t1+=pairs((e*n+1)/4,e); cases++; } }
  printf("s<=%d TypeII=%ld TypeI(e<=%llu)=%ld cases=%ld\n",S,t2,EM,t1,cases); }
