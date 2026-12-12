// adlev: type-ad (delta = 1, al = j-1) centres at level j for many primes p and integer targets tau.
// Data (notes/xi5-all-levels.md §5.1 with 17 -> p): Q = p^(2j-1), P = p^j, 4 d1 x y = Q + D, D | x + y,
// a1 = (x+y)/D, p ∤ a1 d1.  Centres -x/y, -y/x (mod P).  tau is a centre iff x + tau y = 0 or y + tau x = 0 (mod P).
// Bound [paper, notes/xi5-ad.md §3.1]: with x <= y, y >= P/(tau+1), so 4x <= (tau+1)Q/P + 2.
// usage: adlev j pmin pmax mod res taumin taumax   (primes p = res mod `mod`, pmin <= p < pmax)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef unsigned long long u64; typedef __int128 i128; typedef unsigned __int128 u128;
static u64 mulm(u64 a,u64 b,u64 m){return (u64)((u128)a*b%m);}
static u64 inv(u64 a,u64 m){ long long t=0,nt=1; long long r=(long long)m,nr=(long long)(a%m);
  while(nr){long long q=r/nr,x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;} if(r!=1)return 0; return (u64)(t<0?t+(long long)m:t);}
static int isprime(u64 n){ if(n<2)return 0; for(u64 q=2;q*q<=n;q++) if(n%q==0) return 0; return 1; }
static void pr(u128 v){ char t[48]; int k=0; do{t[k++]='0'+(int)(v%10);v/=10;}while(v); while(k) putchar(t[--k]); }
int main(int argc,char**argv){
  int j=atoi(argv[1]); u64 pmin=strtoull(argv[2],0,10), pmax=strtoull(argv[3],0,10), mo=strtoull(argv[4],0,10), re=strtoull(argv[5],0,10);
  u64 tmin=strtoull(argv[6],0,10), tmax=strtoull(argv[7],0,10);
  long long nprimes=0, steps=0, sols=0, hits=0;
  for(u64 p=pmin;p<pmax;p++){ if(p%mo!=re%mo||!isprime(p)) continue; nprimes++;
    u128 P=1; for(int i=0;i<j;i++) P*=p; u128 Q=P; for(int i=0;i<j-1;i++) Q*=p; u128 R=Q/P; // R = p^(j-1)
    if(P>((u128)1<<62)){fprintf(stderr,"P too big\n");return 1;}
    u64 Pm=(u64)P;
    for(u64 tau=tmin;tau<=tmax;tau++){ if(tau%p==0) continue; u64 it=inv(tau%Pm,Pm); if(!it) continue;
      u128 xmax=((tau+1)*R+2)/4;
      for(u64 x=1;x<=xmax;x++){ if(x%p==0) continue;
        u64 rs[2]={ (Pm - mulm(x%Pm,it,Pm))%Pm, (Pm - mulm(x%Pm,tau%Pm,Pm))%Pm };
        u128 ymax=(Q+x)/(4*(u128)x-1);
        for(int s=0;s<2;s++){ if(s==1&&rs[1]==rs[0]) continue;
          u64 xr=x%Pm; u128 y=x+(u128)((rs[s]>=xr)?rs[s]-xr:rs[s]+Pm-xr);
          if(y>ymax) continue;
          u128 n=(u128)4*x*y, Dl=(u128)4*x*P; u128 q=Q/n; i128 rem=(i128)(Q-q*n);
          for(;;){ steps++;
            u128 D=n-(u128)rem;
            if(D<=(u128)x+y){
              u128 d1=q+1;
              if(((u128)x+y)%D==0){ u128 a1=((u128)x+y)/D;
                if(a1%p!=0&&d1%p!=0){ sols++;
                  if(n*d1!=Q+D){fprintf(stderr,"identity failed\n");}
                  u128 m=4*a1*d1; u128 f=m*x-1, h=m*y-1;
                  int okf=((f+tau)%P==0), okh=((h+tau)%P==0);
                  if(!okf&&!okh) fprintf(stderr,"centre mismatch\n");
                  else { hits++; printf("HIT p=%llu j=%d tau=%llu x=%llu y=",p,j,tau,x); pr(y); printf(" D="); pr(D); printf(" a1="); pr(a1); printf(" d1="); pr(d1); printf("\n"); fflush(stdout);} } } }
            y+=P; if(y>ymax) break; n+=Dl;
            u128 qd=q*Dl;
            if(qd>4*n){ q=Q/n; rem=(i128)(Q-q*n); continue; }
            rem-=(i128)qd; while(rem<0){ rem+=(i128)n; q--; }
          }
          } } } }
  fprintf(stderr,"done primes=%lld steps=%lld hits=%lld\n",nprimes,steps,hits);
}
