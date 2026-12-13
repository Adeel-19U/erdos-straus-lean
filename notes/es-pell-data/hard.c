#include <stdio.h>
#include <stdlib.h>
int main(int c,char**v){long N=atol(v[1]);char*s=calloc(N+1,1);for(long i=2;i*i<=N;i++)if(!s[i])for(long j=i*i;j<=N;j+=i)s[j]=1;
 for(long n=3;n<=N;n++)if(!s[n]){long r=n%840;if(r==1||r==121||r==169||r==289||r==361||r==529)printf("%ld\n",n);}return 0;}
