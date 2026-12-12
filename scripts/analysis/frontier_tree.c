// Survivor tree for xi(u) = (u at p, 1 at every other prime), exact at each level j (P = p^j).
// Level-j centres (family classes with v_p(modulus) = j containing xi(u)), three parameter types:
//  ab (II1, I2A centre -e; I4 centre -1/e): a = p^al a1, b = p^(j-al) b1, p ∤ a1 b1,
//      e = 4 a1 b1 k - 1, c e = a + b, gcd(e, 4ab) = 1.
//  B  (II2, II3B, I2B centre -4a²d; I3B centres u² ≡ -4a²d): g | 4a²d+1, p ∤ g, 4ad | gP + 1.
//  ad (I1, II3A, I3A centres -f, -h): a = p^al a1, d = p^(j-al) d1, p ∤ a1 d1, m' = 4 a1 d1,
//      f = m'x - 1, h = m'y - 1, f h = 4a²d + 1  (equivalently x + y = a1 (4 d1 x y - p^(al+j))).
// Bounds are proved in notes/frontier-theory.md; every solution is re-checked.
// usage: frontier_tree p J [print]   (print: list every survivor)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll; typedef unsigned long long ull; typedef __int128 LL; typedef unsigned __int128 ULL;
static ll P, p; static char *tgt, *cov; static ll hitsn[5];
static ll md(LL a, ll m){ LL r = a % m; return (ll)(r < 0 ? r + m : r); }
static ll gcdl(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ ll t = a % b; a = b; b = t; } return a; }
static ll inv(ll a, ll m){ ll t=0,nt=1,r=m,nr=md(a,m); while(nr){ll q=r/nr,x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;} if(r!=1) return -1; return md(t,m);}
static void add(int ty, ll c){ c = md(c, P); if (tgt[c] && !cov[c]) { cov[c] = 1; hitsn[ty]++; } }
// ---- 64-bit factoring (Miller-Rabin + Pollard rho)
static ull mulm(ull a, ull b, ull m){ return (ULL)a * b % m; }
static ull powm(ull a, ull e, ull m){ ull r = 1; a %= m; while (e){ if (e & 1) r = mulm(r, a, m); a = mulm(a, a, m); e >>= 1; } return r; }
static int isprime(ull n){ if (n < 2) return 0; static const ull sp[] = {2,3,5,7,11,13,17,19,23,29,31,37};
  for (int i = 0; i < 12; i++){ if (n % sp[i] == 0) return n == sp[i]; }
  ull d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
  for (int i = 0; i < 12; i++){ ull x = powm(sp[i], d, n); if (x == 1 || x == n - 1) continue; int ok = 0;
    for (int r = 1; r < s; r++){ x = mulm(x, x, n); if (x == n - 1) { ok = 1; break; } } if (!ok) return 0; } return 1; }
static ull rho(ull n){ if (n % 2 == 0) return 2; for (ull c = 1;; c++){ ull x = 2, y = 2, d = 1;
    while (d == 1){ x = (mulm(x, x, n) + c) % n; y = (mulm(y, y, n) + c) % n; y = (mulm(y, y, n) + c) % n; d = gcdl((ll)(x > y ? x - y : y - x), (ll)n); }
    if (d != n) return d; } }
static int nfac; static ull fq[64]; static int fe[64];
static void addf(ull q){ for (int i = 0; i < nfac; i++) if (fq[i] == q) { fe[i]++; return; } fq[nfac] = q; fe[nfac++] = 1; }
static void fact(ull n){ if (n == 1) return; for (ull q = 2; q < 200 && q * q <= n; q++) while (n % q == 0) { addf(q); n /= q; }
  if (n == 1) return; if (isprime(n)) { addf(n); return; } ull d = rho(n); fact(d); fact(n / d); }
static ll DV[1 << 17];
static int divisors(ull n){ nfac = 0; fact(n); int k = 1; DV[0] = 1;
  for (int i = 0; i < nfac; i++){ int cur = k; ull q = 1; for (int e = 1; e <= fe[i]; e++){ q *= fq[i]; for (int z = 0; z < cur; z++) DV[k++] = DV[z] * q; } } return k; }
int main(int argc, char **argv){
  p = atoll(argv[1]); int J = atoi(argv[2]); int pr = argc > 3;
  ll Pmax = 1; for (int i = 0; i < J; i++) Pmax *= p;
  ll *U = malloc(sizeof(ll) * Pmax), nU = 0; U[nU++] = 0; P = 1;
  for (int j = 1; j <= J; j++) {
    ll Pold = P; P *= p; tgt = calloc(P, 1); cov = calloc(P, 1);
    ll *V = malloc(sizeof(ll) * nU * p); ll nV = 0;
    for (ll i = 0; i < nU; i++) for (ll t = 0; t < p; t++) { ll u = U[i] + Pold * t; if (u % p == 0) continue;
      ll r = 1, b = u % p, e = (p - 1) / 2; while (e) { if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } if (r == 1) continue; tgt[u] = 1; V[nV++] = u; }
    memset(hitsn, 0, sizeof hitsn);
    ll pw[64]; pw[0] = 1; for (int i = 1; i <= 2 * j; i++) pw[i] = pw[i - 1] * p;
    // ---- ab
    for (int al = 0; al <= j; al++) for (int cas = 0; cas < 2; cas++) {
      ll X = cas == 0 ? pw[al] : pw[j - al], Y = cas == 0 ? pw[j - al] : pw[al];   // free variable s1 pairs with X
      // solve for t1:  t1 = (c + Y s1) / (4 s1 k c - X);  (cas 0: s1 = b1, t1 = a1;  cas 1: s1 = a1, t1 = b1)
      for (ll s1 = 1; 4 * s1 <= 2 * X + 1; s1++) { if (s1 % p == 0) continue;
        for (ll k = 1; 4 * s1 * k <= 2 * X + 1; k++) {
          ll cmax = (ll)(((LL)X + (LL)Y * s1) / (4 * s1 * k - 1));
          for (ll c = 1; c <= cmax; c++) {
            LL den = (LL)4 * s1 * k * c - X; if (den <= 0) continue;
            LL num = (LL)c + (LL)Y * s1; if (num % den) continue;
            ll t1 = (ll)(num / den); if (t1 % p == 0) continue;
            ll a1 = cas == 0 ? t1 : s1, b1 = cas == 0 ? s1 : t1;
            LL a = (LL)pw[al] * a1, b = (LL)pw[j - al] * b1; LL e = (LL)4 * a1 * b1 * k - 1;
            if ((a + b) % e || (a + b) / e != c) { fprintf(stderr, "ab check failed\n"); continue; }
            ll el = (ll)e; if (gcdl(el, 4 * a1) != 1 || gcdl(el, b1) != 1 || el % p == 0) continue;
            add(0, -el); add(1, -inv(el % P, P));
          }
        }
      }
    }
    // ---- B
    for (ll d = 1; 4 * d <= 2 * P + 1; d++) for (ll m0 = 1; 4 * d * m0 <= 2 * P + 1; m0++) {
      ull N = (ull)4 * d * m0 * m0 + 1; int nd = divisors(N); ll m4 = 4 * d * m0;
      for (int i = 0; i < nd; i++) { ll g = DV[i]; if (g % p == 0) continue;
        LL t = (LL)g * P + 1; if (t % m4) continue; ll M0 = (ll)(t / m4); if (M0 < m0 || (m0 + M0) % g) continue;
        ll as[2] = { m0, M0 };
        for (int s = 0; s < 2; s++) { ll a = as[s];
          if (((LL)g * P + 1) % ((LL)4 * a * d) || ((LL)4 * a % g * a % g * d + 1) % g) { fprintf(stderr, "B check failed\n"); continue; }
          ll c = md(-(LL)4 * (a % P) % P * (a % P) % P * d, P); add(2, c);
          for (ll v = 0; v < nV; v++) if ((LL)V[v] * V[v] % P == c) add(3, V[v]); }
      }
    }
    // ---- ad
    for (int al = 0; al <= j; al++) { ll Q = pw[al + j];
      for (ll x = 1; ; x++) { if (4 * x * x > Q + 2 * x) break;
        for (ll d1 = 1; (LL)4 * d1 * x * x <= Q + 2 * x; d1++) { if (d1 % p == 0) continue;
          ll ylo = Q / (4 * d1 * x) + 1; if (ylo < x) ylo = x; ll yhi = (Q + x) / (4 * d1 * x - 1);
          for (ll y = ylo; y <= yhi; y++) {
            LL E = (LL)4 * d1 * x * y - Q; if (E <= 0) continue; if ((x + y) % E) continue;
            ll a1 = (ll)((x + y) / E); if (a1 % p == 0) continue;
            LL a = (LL)pw[al] * a1, d = (LL)pw[j - al] * d1, mp = (LL)4 * a1 * d1;
            LL f = mp * x - 1, h = mp * y - 1;
            if (f * h != 4 * a * a * d + 1) { fprintf(stderr, "ad check failed\n"); continue; }
            add(4, -(ll)(f % P)); add(4, -(ll)(h % P));
          }
        }
      }
    }
    nU = 0; for (ll v = 0; v < nV; v++) if (!cov[V[v]]) U[nU++] = V[v];
    printf("level %d (mod %lld): %lld lifts, %lld covered (ab:-e %lld, ab:-1/e %lld, B %lld, I3B %lld, ad %lld), %lld survive (%.4f)\n",
      j, P, nV, nV - nU, hitsn[0], hitsn[1], hitsn[2], hitsn[3], hitsn[4], nU, nV ? (double)nU / nV : 0.0);
    if (pr || nU < 30) { printf("  survivors:"); for (ll i = 0; i < nU && i < (pr ? nU : 60); i++) printf(" %lld", U[i]); printf("\n"); }
    fflush(stdout); free(tgt); free(cov); free(V);
    if (!nU) break;
  }
}
