/* Brief 130: general enlargement search (heuristic guide; results re-certified exactly in Python).
   Each divisor d>1 of N (exponent vector e) is enlarged to the divisor keeping exactly the primes in a
   nonempty T(d) subset of supp(e) (exponents unchanged on T): contributes prod_{i in T} p_i^(s_i-e_i) blocks
   to alpha(T). Objective: Z(1) of Theorem B, ubar_I = alpha(I)/prod_{i in I} y_i, y_i = p_i^s_i - alpha({i}).
   usage: opt seed iters p1 s1 p2 s2 ...   prints best Z(1) and the choice T(d) per divisor. */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define MAXN 10
int n, P[MAXN], S[MAXN], nd; int E[20000][MAXN]; int sup[20000]; int ch[20000], best_ch[20000];
double pw[MAXN][40]; double alpha[1<<MAXN];
static unsigned long long rs=88172645463325252ULL; static double rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return (rs>>11)*(1.0/9007199254740992.0);}
double wt(int d,int T){double b=1;for(int i=0;i<n;i++)if(T>>i&1)b*=pw[i][S[i]-E[d][i]];return b;}
#define DG 6
double Zval(void){ static double u[1<<MAXN], Z[1<<MAXN][DG]; double y[MAXN];
  for(int i=0;i<n;i++){y[i]=pw[i][S[i]]-alpha[1<<i]; if(y[i]<=0) return -1e9;}
  int F=1<<n; for(int m=0;m<F;m++){ if(__builtin_popcount(m)<2){u[m]=0;continue;} double d=1; for(int i=0;i<n;i++) if(m>>i&1) d*=y[i]; u[m]=alpha[m]/d; }
  for(int k=0;k<DG;k++)Z[0][k]=0; Z[0][0]=1;
  for(int m=1;m<F;m++){ int lo=m&-m; int rest=m^lo; double acc[DG]; for(int k=0;k<DG;k++)acc[k]=Z[rest][k];
    for(int J=rest;J;J=(J-1)&rest){ double w=u[J|lo]; if(w==0)continue; double*z=Z[m^(J|lo)]; for(int k=0;k+1<DG;k++) acc[k+1]-=w*z[k]; }
    for(int k=0;k<DG;k++)Z[m][k]=acc[k]; }
  double*z=Z[F-1]; /* objective: min Bernstein coefficient at degree BD (a lower bound for min_[0,1] Z) */
  #define BD 24
  static double C[BD+1][BD+1]; static int init=0; if(!init){for(int i=0;i<=BD;i++){C[i][0]=1;for(int j=1;j<=i;j++)C[i][j]=C[i-1][j-1]+(j<i?C[i-1][j]:0);} init=1;}
  double mn=1e18; for(int j=0;j<=BD;j++){ double b=0; for(int i=0;i<=j && i<DG;i++) b+=C[j][i]/C[BD][i]*z[i]; if(b<mn)mn=b; }
  return mn; }
int main(int argc,char**argv){ int seed=atoi(argv[1]); long iters=atol(argv[2]); n=(argc-3)/2; rs+=seed*7919;
  for(int i=0;i<n;i++){P[i]=atoi(argv[3+2*i]);S[i]=atoi(argv[4+2*i]); pw[i][0]=1; for(int k=1;k<40;k++)pw[i][k]=pw[i][k-1]*P[i];}
  /* enumerate divisors */
  int e[MAXN]={0}; nd=0; while(1){ int i=0; while(i<n && e[i]==S[i]){e[i]=0;i++;} if(i==n)break; e[i]++;
    memcpy(E[nd],e,sizeof e); int m=0; for(int j=0;j<n;j++) if(e[j]) m|=1<<j; sup[nd]=m; nd++; }
  /* start: BFF rules with hub 0: supports {0,i}, e0==1 -> drop 0 ; else identity */
  memset(alpha,0,sizeof alpha);
  for(int d=0;d<nd;d++){ int m=sup[d]; int T=m; if(__builtin_popcount(m)==2 && (m&1) && E[d][0]==1) T=m^1; ch[d]=T; alpha[T]+=wt(d,T);} 
  double cur=Zval(), best=cur; memcpy(best_ch,ch,sizeof ch);
  /* coordinate descent sweeps then SA */
  for(int sweep=0;sweep<30;sweep++){ int imp=0;
    for(int d=0;d<nd;d++){ int m=sup[d]; int bT=ch[d]; double bz=cur; alpha[ch[d]]-=wt(d,ch[d]);
      for(int T=m;T;T=(T-1)&m){ alpha[T]+=wt(d,T); double z=Zval(); alpha[T]-=wt(d,T); if(z>bz+1e-13){bz=z;bT=T;} }
      if(bT!=ch[d]) imp=1; ch[d]=bT; alpha[bT]+=wt(d,bT); cur=bz; }
    if(!imp)break; }
  if(cur>best){best=cur;memcpy(best_ch,ch,sizeof ch);}
  fprintf(stderr,"after descent Z1=%.6f\n",cur);
  double T0=getenv("T0")?atof(getenv("T0")):0.003; for(long it=0;it<iters;it++){ double temp=T0*(1.0-(double)it/iters)+1e-7;
    int d=(int)(rnd()*nd); int m=sup[d]; int k=__builtin_popcount(m); if(k==1) continue; int T; do{ T=(int)(rnd()*(1<<n)) & m; }while(!T || T==ch[d]); if(k==1) continue;
    alpha[ch[d]]-=wt(d,ch[d]); alpha[T]+=wt(d,T); double z=Zval();
    if(z>=cur || rnd()<exp((z-cur)/temp)){ ch[d]=T; cur=z; if(cur>best){best=cur;memcpy(best_ch,ch,sizeof ch);} }
    else { alpha[T]-=wt(d,T); alpha[ch[d]]+=wt(d,ch[d]); } }
  /* final descent from best */
  memcpy(ch,best_ch,sizeof ch); memset(alpha,0,sizeof alpha); for(int d=0;d<nd;d++) alpha[ch[d]]+=wt(d,ch[d]); cur=Zval();
  for(int sweep=0;sweep<30;sweep++){ int imp=0;
    for(int d=0;d<nd;d++){ int m=sup[d]; int bT=ch[d]; double bz=cur; alpha[ch[d]]-=wt(d,ch[d]);
      for(int T=m;T;T=(T-1)&m){ alpha[T]+=wt(d,T); double z=Zval(); alpha[T]-=wt(d,T); if(z>bz+1e-13){bz=z;bT=T;} }
      if(bT!=ch[d]) imp=1; ch[d]=bT; alpha[bT]+=wt(d,bT); cur=bz; }
    if(!imp)break; }
  printf("Z1 %.9f\n",cur);
  for(int d=0;d<nd;d++){ if(ch[d]==sup[d]) continue; printf("D"); for(int i=0;i<n;i++)printf(" %d",E[d][i]); printf(" T %d\n",ch[d]); }
  return 0; }
