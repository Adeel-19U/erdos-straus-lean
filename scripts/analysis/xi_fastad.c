// fastad: type-ad (delta = 1, al = j-1) centres tau at level j for primes p, via the (c, c~) reduction of
// notes/xi5-ad.md §1:  k = 4 d1 s^2,  c = 4 d1 s x - tau rho,  c~ = 4 d1 s y - rho  (rho = p^(j-1), x + tau y = s p^j)
//   c + tau c~ = (k p - 2 tau) rho,   c c~ = tau rho^2 + k D,   D <= c + rho,   D <= c~ + tau rho.
// F(c) = c^2 - (kp - 2tau) rho c + tau^2 rho^2 = -k tau D,  G(c~) = tau c~^2 - (kp - 2tau) rho c~ + tau rho^2 = -k D.
// Every solution has c <= (kp-2tau)rho/2 (regime S) or c~ <= (kp-2tau)rho/(2 tau) (regime L); in each regime the
// admissible c (resp. c~) form a short initial segment above the small root (§1.3), and k is bounded (§1.4).
// Every candidate is re-checked from the definitions (4 d1 x y = Q + D, D | x + y, p ∤ a1 d1, centre).
// usage: fastad j pmin pmax mod res tau [tau ...]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef __int128 i128; typedef unsigned __int128 u128;
static int isprime(u64 n){ if(n<2)return 0; if(n%2==0) return n==2; for(u64 q=3;q*q<=n;q+=2) if(n%q==0) return 0; return 1; }
static void pr(i128 v){ char t[48]; int k=0; if(v<0){putchar('-');v=-v;} do{t[k++]='0'+(int)(v%10);v/=10;}while(v); while(k) putchar(t[--k]); }
static long long hits=0, cands=0, kcount=0;
static void check(u64 p,int j,u64 tau,i128 rho,u64 d1,u64 s,i128 x,i128 y,const char*reg);
static void check(u64 p,int j,u64 tau,i128 rho,u64 d1,u64 s,i128 x,i128 y,const char*reg){
  i128 P=rho*(i128)p, Q=P*rho;
  if(x<1||y<1) return;
  if(x+(i128)tau*y!=(i128)s*P) return;
  i128 n=(i128)4*d1*x*y; i128 D=n-Q; if(D<1||D>x+y) return;
  if((x+y)%D) return; i128 a1=(x+y)/D;
  if(a1%p==0||d1%p==0) return;
  i128 m=4*a1*(i128)d1; i128 f=m*x-1, h=m*y-1;
  // f h = 4 a1^2 d1 Q + 1 and -f = tau (mod P)
  if(f%P!=(P-(i128)tau%P)%P && h%P!=(P-(i128)tau%P)%P){ fprintf(stderr,"centre mismatch\n"); return; }
  hits++; printf("HIT p=%llu j=%d tau=%llu reg=%s d1=%llu s=%llu x=",p,j,tau,reg,d1,s); pr(x); printf(" y="); pr(y);
  printf(" D="); pr(D); printf(" a1="); pr(a1); printf("\n"); fflush(stdout);
}
void runrho(u64 p,int j,i128 rho,u64*taus,int nt,int forcebig){
    for(int ti=0;ti<nt;ti++){ u64 tau=taus[ti]; if(tau%p==0) continue;
      i128 KS, KL;
      if(p>=8*tau+8||forcebig){ KS=(4*(i128)tau*tau*rho+2*tau+1)/p+1; KL=(4*(i128)tau*rho+2*tau+1)/p+1; }
      else { KS=KL=16*(i128)tau*tau*rho+64; }   // small p: generous (only used for cross-checks)
      i128 Kmax=KS>KL?KS:KL;
      int big=forcebig||(p>=8*tau+8);
      i128 Smax = big ? Kmax : ((i128)(tau+1)*rho)/2+1;
      for(u64 s=1;(big ? (i128)4*s*s<=Kmax : (i128)s<=Smax);s++) for(u64 d1=1;(big ? (i128)4*d1*s*s<=Kmax : (i128)(4*d1-2)*s<=(i128)(tau+1)*rho);d1++){
        i128 k=(i128)4*d1*s*s; kcount++; i128 B=k*(i128)p-2*(i128)tau; if(B<=0) continue;
        long double disc=(long double)B*(long double)B-4.0L*tau*tau; if(disc<0) continue;
        long double th=2.0L*tau*tau/((long double)B+sqrtl(disc));   // small root theta_-
        i128 md=4*(i128)d1*s;
        // regime S: c >= 1, F(c) < 0, -F(c) <= k tau (c + rho)
        if(!big||k<=KS){ i128 c=(i128)(th*(long double)rho); if(c<1)c=1;
          #define FF(c) ((c)*(c)-B*rho*(c)+(i128)tau*tau*rho*rho)
          {int g=0; while(c>1 && FF(c-1)<0 && g<8){c--;g++;} g=0; while(FF(c)>=0 && g<8){c++;g++;} if(g>=8) goto skipS;}
          for(int extra=0;;c++){ i128 F=FF(c); if(F>=0) break; i128 nF=-F;
            if(nF>(i128)k*tau*(c+rho)){ if(++extra>2) break; continue; }
            cands++;
            if(nF%((i128)k*tau)) continue; i128 D=nF/((i128)k*tau); if((c+rho)%D) continue;
            if((c+(i128)tau*rho)%md) continue; i128 x=(c+(i128)tau*rho)/md;
            i128 ct=(B*rho-c); if(ct%tau) continue; ct/=tau; if((ct+rho)%md) continue; i128 y=(ct+rho)/md;
            check(p,j,tau,rho,d1,s,x,y,"S"); } skipS:; }
        // regime L: c~ >= 1, G(c~) < 0, -G <= k (c~ + tau rho)
        if(!big||k<=KL){ long double z=th/tau; i128 c=(i128)(z*(long double)rho); if(c<1)c=1;
          #define GG(c) ((i128)tau*(c)*(c)-B*rho*(c)+(i128)tau*rho*rho)
          {int g=0; while(c>1 && GG(c-1)<0 && g<8){c--;g++;} g=0; while(GG(c)>=0 && g<8){c++;g++;} if(g>=8) goto skipL;}
          for(int extra=0;;c++){ i128 G=GG(c); if(G>=0) break; i128 nG=-G;
            if(nG>(i128)k*(c+(i128)tau*rho)){ if(++extra>2) break; continue; }
            cands++;
            if(nG%k) continue; i128 D=nG/k; if((c+(i128)tau*rho)%D) continue;
            if((c+rho)%md) continue; i128 y=(c+rho)/md;
            i128 cc=B*rho-(i128)tau*c; if((cc+(i128)tau*rho)%md) continue; i128 x=(cc+(i128)tau*rho)/md;
            check(p,j,tau,rho,d1,s,x,y,"L"); } skipL:; }
      } }
}
static int GEN=0; static i128 GRHO=0;
int main(int argc,char**argv){
  if(argv[1][0]=='G'){ GEN=1; u64 p=strtoull(argv[2],0,10), r0=strtoull(argv[3],0,10), r1=strtoull(argv[4],0,10); int nt=argc-5; u64 taus[64];
    for(int i=0;i<nt;i++) taus[i]=strtoull(argv[5+i],0,10);
    extern void runrho(u64 p,int j,i128 rho,u64*taus,int nt,int forcebig);
    for(u64 R=r0;R<=r1;R++) runrho(p,0,(i128)R,taus,nt,1);
    fprintf(stderr,"done hits=%lld cands=%lld\n",hits,cands); return 0; }
  int j=atoi(argv[1]); u64 pmin=strtoull(argv[2],0,10), pmax=strtoull(argv[3],0,10), mo=strtoull(argv[4],0,10), re=strtoull(argv[5],0,10);
  int nt=argc-6; u64 taus[64]; for(int i=0;i<nt;i++) taus[i]=strtoull(argv[6+i],0,10);
  long long np=0;
  for(u64 p=pmin;p<pmax;p++){ if(p%mo!=re%mo||!isprime(p)) continue; np++;
    i128 rho=1; for(int i=0;i<j-1;i++) rho*=p;
    runrho(p,j,rho,taus,nt,0);
  }
  fprintf(stderr,"done primes=%lld k-pairs=%lld candidates=%lld hits=%lld\n",np,kcount,cands,hits);
}
