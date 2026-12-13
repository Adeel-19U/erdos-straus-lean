static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){ if(n%2==0)return 2; for(u64 c=1;;c++){ u64 x=2,y=2,d=1,q=1,ys=0; u64 r=1,m=128; 
  do{ x=y; for(u64 i=0;i<r;i++) y=(mulmod(y,y,n)+c)%n; u64 k=0; do{ ys=y; for(u64 i=0;i<m&&i<r-k;i++){ y=(mulmod(y,y,n)+c)%n; q=mulmod(q, x>y?x-y:y-x, n);} d=gcdu(q,n); k+=m;}while(k<r&&d==1); r*=2;}while(d==1);
  if(d==n){ do{ ys=(mulmod(ys,ys,n)+c)%n; d=gcdu(x>ys?x-ys:ys-x,n);}while(d==1);} if(d!=n) return d; } }
static void fac_rec(u64 n,u64*q,int*a,int*k){ if(n==1)return; if(isprime64(n)){ for(int i=0;i<*k;i++) if(q[i]==n){a[i]++;return;} q[*k]=n;a[*k]=1;(*k)++;return;} u64 d=rho(n); fac_rec(d,q,a,k); fac_rec(n/d,q,a,k);}
static int factor2(u64 n,u64*q,int*a){int k=0; for(int i=0;i<168;i++){u64 p=PR[i]; if(n%p==0){int c=0;while(n%p==0){n/=p;c++;}q[k]=p;a[k]=c;k++;}} fac_rec(n,q,a,&k); return k;}
