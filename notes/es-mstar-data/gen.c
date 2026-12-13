/* gen hard primes in [lo,hi) with stride sampling: print every k-th */
#include "common.h"
int main(int c,char**v){u64 lo=strtoull(v[1],0,10),hi=strtoull(v[2],0,10);int k=atoi(v[3]);int sq=c>4;long cnt=0;
 if(sq){ for(u64 s=(u64)sqrt((double)lo);s*s<hi;s++){ if(s*s<lo)continue; if(s%2&&s%3&&s%5&&s%7){ if(cnt++%k==0)printf("%llu\n",s*s);} } return 0;}
 for(u64 p=lo|1;p<hi;p+=2){ if(!hardclass(p))continue; if(isprime64(p)){ if(cnt++%k==0)printf("%llu\n",p);} } }
