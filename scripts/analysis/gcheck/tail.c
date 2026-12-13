/* Brief 91: least ell for the primes with none <= 10^4. stdin: gsets output (increasing ell); arg: nohit tsv. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); char ln[1<<16]; ll p[1000]; int s[1000],n=0; fgets(ln,sizeof ln,f);
  while(fscanf(f,"%lld %d",&p[n],&s[n])==2) n++; fclose(f);
  ll best[1000]={0}; int left=n; static char line[1<<20]; ll lastl=0;
  while(left && fgets(line,sizeof line,stdin)){ char*q=line; ll l=strtoll(q,&q,10); lastl=l; ll rs[4096]; int nr=0;
    for(;;){ char*e; ll r=strtoll(q,&e,10); if(e==q) break; rs[nr++]=r; q=e; }
    for(int i=0;i<n;i++) if(!best[i]){ ll m=p[i]%l; for(int j=0;j<nr;j++) if(rs[j]==m){ best[i]=l; left--; break; } } }
  printf("p\tS7\tleast_ell\t# searched ell <= %lld\n",lastl); for(int i=0;i<n;i++) printf("%lld\t%d\t%lld\n",p[i],s[i],best[i]); return 0; }
