/* Brief 68. Which residues r = p/q are "full": every odd prime l not dividing p*q with (-pq/l) = -1 has -r in E(l),
   where E(l) = { -a/c mod l : a, c, d >= 1, d | a + c, 4ac | l + d } (Lemma 1 of notes/nonsq.md with Z = l)?
   Usage: gcc -O2 -o nbf scripts/analysis/nonsq_b_full.c && ./nbf L P R [Efile]
   scans all coprime p/q with p, q <= P, and r = n, 1/n for n <= R, over primes l <= L; prints every r with at most
   2 failures. If Efile is given, the table E(l) is also written there (binary: long l, then l bytes). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static long pw(long b,long e,long m){long r=1;b%=m;if(b<0)b+=m;while(e){if(e&1)r=r*b%m;b=b*b%m;e>>=1;}return r;}
static long gcd(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
int main(int argc,char**argv){
  long L=atol(argv[1]),P=atol(argv[2]),R=atol(argv[3]); FILE*f=argc>4?fopen(argv[4],"wb"):NULL;
  char*isp=calloc(L+1,1); for(long i=2;i<=L;i++)isp[i]=1;
  for(long i=2;i*i<=L;i++) if(isp[i]) for(long j=i*i;j<=L;j+=i) isp[j]=0;
  long n=0,*Ls=malloc(sizeof(long)*L); char**E=malloc(sizeof(char*)*L);
  for(long l=3;l<=L;l++){ if(!isp[l]) continue; char*e=calloc(l,1);
    for(long d=1;3*d<=l+6;d++){ long N=l+d; if(N%4) continue; long m=N/4;   /* d | a+c <= ac+1 <= m+1 */
      for(long a=1;a<=m;a++){ if(m%a) continue; long ma=m/a;
        for(long c=1;c<=ma;c++){ if(ma%c||(a+c)%d) continue;
          e[((l-a%l)%l)*pw(c,l-2,l)%l]=1; }}}
    if(f){fwrite(&l,sizeof(long),1,f);fwrite(e,1,l,f);} Ls[n]=l;E[n]=e;n++; }
  if(f) fclose(f);
  for(long p=1;p<=(P>R?P:R);p++) for(long q=1;q<=(P>R?P:R);q++){
    if(gcd(p,q)!=1) continue; if(!((p<=P&&q<=P)||(q==1&&p<=R)||(p==1&&q<=R))) continue;
    int bad=0,tot=0; long fb=0;
    for(long i=0;i<n;i++){ long l=Ls[i]; if((p*q)%l==0) continue;
      if(pw(-(p*q%l),(l-1)/2,l)!=l-1) continue; tot++;
      long x=(l-p%l)%l*pw(q,l-2,l)%l; if(!E[i][x]){bad++; if(!fb)fb=l;} }
    if(bad<=2) printf("r = %ld/%ld: %d primes with (-pq/l) = -1, %d failures%s\n",p,q,tot,bad,bad?" (near miss)":"");
  }
  return 0; }
