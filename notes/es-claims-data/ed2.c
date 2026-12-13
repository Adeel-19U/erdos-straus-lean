/* Dyachenko arXiv 2511.07465, method ED2 (Thm 9.19 / 9.21 (I)): triples (delta,b,c) with
   (4b-1)(4c-1) = 4*P*delta+1, b<=c, delta | b*c, b*c/delta <= b*P, giving 4/P = 1/A + 1/(bP) + 1/(cP), A = bc/delta.
   For each P on stdin: number of triples with delta <= DMAX, and the least max(b,c)=c over them.
   Exact; trial division. Usage: ed2 DMAX < list */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
int main(int argc,char**argv){u64 D=strtoull(argv[1],0,10),P;
 while(scanf("%llu",&P)==1){u64 cnt=0,minc=0,mind=0;
  for(u64 d=1;d<=D;d++){u64 N=4*P*d+1;
   for(u64 r=3;r*r<=N;r+=4){ if(N%r) continue; u64 s=N/r; if(s%4!=3) continue;
     u64 b=(r+1)/4,c=(s+1)/4; if((b*c)%d) continue; if(b*c/d>b*P) continue;
     cnt++; if(!minc||c<minc){minc=c;mind=d;} } }
  printf("%llu %llu %llu %llu\n",P,cnt,minc,mind);} return 0;}
