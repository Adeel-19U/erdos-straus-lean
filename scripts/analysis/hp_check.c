/* hp_check.c -- Brief 22 check on all primes p < HI with p mod 840 in Mordell's six classes.  [computed]
 * For each such prime:
 *   n2 = least non-residue prime; tag of p mod n2 (G / W / P, for n2 <= 61; table gtab.txt);
 *   if p mod n2 in G_{n2}: verify the single witness from the table directly (4ab | p+e or 4ab | ep+1, e | a+b);
 *   L(p) = least non-residue prime q with p mod q in G_q (q <= QMAX); verify its witness directly;
 *   rank of L among the non-residue primes of p.
 * Primes by a segmented sieve restricted to the six classes mod 840.
 * usage: hp_check lo hi gtab.txt                                                     */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
#define QMAX 10000
static int CLS[6]={1,121,169,289,361,529};
static int *gidx[QMAX+1];           /* gidx[q][s] = witness index or -1 */
static int wa[20000],wb[20000],we[20000],wk[20000],nw=0;
static char tagW[62][62];
static int pr[QMAX+1],npr=0;          /* primes 11..QMAX */
static unsigned char *qrt[QMAX+1];     /* qrt[q][x] = 1 if x is a QR mod q */
static int check(u64 p,int i){ u64 a=wa[i],b=wb[i],e=we[i]; if((a+b)%e) return 0;
  u128 m=(u128)4*a*b; if(wk[i]==2) return ((u128)p+e)%m==0; return ((u128)p*e+1)%m==0; }
int main(int argc,char**argv){
  u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
  FILE*f=fopen(argv[3],"r"); char t[4]; int q,s,a,b,e,k;
  for(int x=11;x<=QMAX;x++) gidx[x]=0;
  for(int x=11;x<=QMAX;x++){ int ok=1; for(int d=2;d*d<=x;d++) if(x%d==0){ok=0;break;} if(ok){ pr[npr++]=x; gidx[x]=malloc(sizeof(int)*x); for(int i=0;i<x;i++) gidx[x][i]=-1;
      qrt[x]=calloc(x,1); for(long i=1;i<x;i++) qrt[x][(i*i)%x]=1; } }
  while(fscanf(f,"%3s",t)==1){ if(t[0]=='G'){ fscanf(f,"%d %d %d %d %d %d",&q,&s,&a,&b,&e,&k); wa[nw]=a;wb[nw]=b;we[nw]=e;wk[nw]=k; gidx[q][s]=nw++; }
    else { fscanf(f,"%d %d",&q,&s); tagW[q][s]=1; } }
  /* sieve primes up to sqrt(hi) */
  u64 sq=1; while((u128)sq*sq<hi) sq++; 
  char*cmp=calloc(sq+1,1); int *sp=malloc(sizeof(int)*(sq/2+10)); int nsp=0;
  for(u64 i=2;i<=sq;i++) if(!cmp[i]){ if(i>7) sp[nsp++]=i; for(u64 j=i*i;j<=sq;j+=i) cmp[j]=1; }
  /* stats */
  u64 total=0, gcount[62]={0}, gfail=0, wcnt[62]={0}, pcnt[62]={0}, notfound=0, Lfail=0;
  u64 rankhist[400]={0}; u64 maxL=0,maxLp=0; int maxrank=0; u64 maxrankp=0;
  u64 n2hist[400]={0}; static u64 rescnt[62][62];
  const u64 SEG=1<<22; /* indices per segment per class */
  unsigned char *mark=malloc(SEG);
  u64 i0=lo/840, i1=hi/840+1;
  for(u64 base=i0; base<i1; base+=SEG){
    u64 len = (base+SEG<i1)? SEG : i1-base;
    for(int c=0;c<6;c++){
      memset(mark,0,len);
      for(int j=0;j<nsp;j++){ u64 P=sp[j]; u64 start=base*840+CLS[c]; /* first index i>=0 in segment with (start+840 i) % P == 0 */
        u64 r=start%P; u64 inv840; /* solve 840 i = -r mod P */
        /* modular inverse of 840 mod P */
        long long A=840%P, M=P, x0=0,x1=1; long long aa=A, mm=M; while(aa>1){ long long qq=aa/mm, tt=mm; mm=aa%mm; aa=tt; tt=x0; x0=x1-qq*x0; x1=tt; } if(x1<0) x1+=P; inv840=x1;
        u64 i=((P-r)%P)*inv840%P;
        /* do not cross out P itself */
        for(;i<len;i+=P){ u64 n=start+840*i; if(n!=P) mark[i]=1; }
      }
      for(u64 i=0;i<len;i++){ if(mark[i]) continue; u64 p=(base+i)*840+CLS[c]; if(p<lo||p>=hi||p<840) continue;
        total++;
        /* non-residue primes of p in order */
        int rk=0, n2=0, L=0, Lrank=-1;
        for(int j=0;j<npr;j++){ int qq=pr[j]; int pm=p%qq; if(qrt[qq][pm]) continue;
          if(!n2) n2=qq;
          if(gidx[qq][pm]>=0){ L=qq; Lrank=rk; if(!check(p,gidx[qq][pm])) Lfail++; break; }
          rk++; }
        if(n2<400) n2hist[n2]++;
        if(n2 && n2<=61){ int s2=p%n2; rescnt[n2][s2]++; if(gidx[n2][s2]>=0){ gcount[n2]++; if(!check(p,gidx[n2][s2])) gfail++; }
          else if(tagW[n2][s2]) wcnt[n2]++; else pcnt[n2]++; }
        if(!L){ notfound++; fprintf(stderr,"L not found p=%llu\n",p); continue; }
        if(Lrank<400) rankhist[Lrank]++;
        if((u64)L>maxL){maxL=L;maxLp=p;}
        if(Lrank>maxrank){maxrank=Lrank;maxrankp=p;}
      }
    }
  }
  printf("range [%llu,%llu) primes %llu\n",lo,hi,total);
  printf("Lfail %llu gfail %llu L-notfound %llu maxL %llu (p=%llu) maxrank %d (p=%llu)\n",Lfail,gfail,notfound,maxL,maxLp,maxrank,maxrankp);
  printf("by n2 (<=61): n2 G W P\n");
  for(int l=11;l<=61;l++) if(gcount[l]+wcnt[l]+pcnt[l]) printf("%d %llu %llu %llu\n",l,gcount[l],wcnt[l],pcnt[l]);
  printf("rank hist:"); for(int r=0;r<400;r++) if(rankhist[r]) printf(" %d:%llu",r,rankhist[r]); printf("\n");
  printf("per residue (n2 s count):"); for(int l=11;l<=61;l++) for(int r=0;r<l;r++) if(rescnt[l][r]) printf(" %d,%d:%llu",l,r,rescnt[l][r]); printf("\n");
  printf("n2 hist:"); for(int r=0;r<400;r++) if(n2hist[r]) printf(" %d:%llu",r,n2hist[r]); printf("\n");
  return 0;
}
