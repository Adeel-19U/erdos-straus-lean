// Independent cross-check of frontier_tree.c (different parametrisation of the "ad" and "B" types,
// smallest-prime-factor sieve instead of Pollard rho). Levels 1-3 must agree with frontier_tree.c.
// usage: frontier_tree_alt p J   (J <= 3 for p = 17: the sieve has size p^(2J)/2)
// Survivor tree for the points xi(u) = (u at p, 1 at every other prime): U_j = nonresidues u mod p^j,
// lifting U_{j-1}, that are not congruent mod p^j to any level-j centre (a family class with
// v_p(modulus) = j). Centres are enumerated exactly, within bounds proved in the notes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 LL;
static ll P, p; static char *tgt, *cov;
static ll md(LL a, ll m){ LL r = a % m; return (ll)(r < 0 ? r + m : r); }
static ll gcdl(ll a, ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ ll t = a % b; a = b; b = t; } return a; }
static ll inv(ll a, ll m){ ll t=0,nt=1,r=m,nr=md(a,m); while(nr){ll q=r/nr,x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;} if(r!=1) return -1; return md(t,m);}
static ll hitsn[5];
static void add(int ty, ll c){ c = md(c, P); if (tgt[c] && !cov[c]) { cov[c] = 1; hitsn[ty]++; } }
static int *spf; static ll SPFN;
static int divs_small(ll n, ll *out){ int k=0; for(ll d=1;(LL)d*d<=n;d++) if(n%d==0){ out[k++]=d; if(d!=n/d) out[k++]=n/d; } return k; }
static ll D[1<<16];
int main(int argc, char **argv){
  p = atoll(argv[1]); int J = atoi(argv[2]);
  ll *U = malloc(sizeof(ll) * 2), nU = 0; ll Pmax = 1; for (int i = 0; i < J; i++) Pmax *= p;
  SPFN = Pmax * Pmax / 2 + 4; spf = calloc(SPFN + 1, sizeof(int));
  for (ll i = 2; i <= SPFN; i++) if (!spf[i]) for (ll k = i; k <= SPFN; k += i) if (!spf[k]) spf[k] = (int)i;
  P = 1; U = malloc(sizeof(ll) * Pmax); U[nU++] = 0;   // level 0: the single class 0 mod 1
  for (int j = 1; j <= J; j++) {
    ll Pold = P; P *= p; tgt = calloc(P, 1); cov = calloc(P, 1);
    ll ntg = 0; ll *V = malloc(sizeof(ll) * nU * p); ll nV = 0;
    for (ll i = 0; i < nU; i++) for (ll t = 0; t < p; t++) { ll u = U[i] + Pold * t; if (u % p == 0) continue;
      ll r=1,b=u%p,e=(p-1)/2; while(e){ if(e&1) r=r*b%p; b=b*b%p; e>>=1; } if (r == 1) continue; tgt[u] = 1; V[nV++] = u; }
    memset(hitsn, 0, sizeof hitsn);
    // ab type (II1, I2A: centre -e; I4: centre -1/e)
    for (ll a = 1; a <= P; a++) for (ll c = 1; c <= a + P / (2 * a) + 1; c++) {
      ll kmax = (ll)(((LL)P * (a + c + 1)) / (4 * a * c)) + 1;
      for (ll k = 1; k <= kmax; k++) {
        LL den = (LL)4 * a * k * c - P; if (den <= 0) continue;
        LL num = (LL)P + (LL)4 * a * a * k; if (num % den) continue;
        ll e = (ll)(num / den); ll b = e * c - a; if (b < a) continue;
        LL ab4 = (LL)4 * a * b; if (ab4 % P) continue; ll mp = (ll)(ab4 / P); if (mp % p == 0) continue;
        if ((e + 1) % mp || (a + b) % e || gcdl(e, 4 * a) != 1 || gcdl(e, b) != 1) continue;
        add(0, -e); add(1, -inv(e, P));
      }
    }
    // B type (II2, II3B, I2B: centre -4a²d; I3B: u² ≡ -4a²d)
    for (ll d = 1; 4 * d <= 2 * P + 1; d++) for (ll m0 = 1; 4 * d * m0 <= 2 * P + 1; m0++) {
      ll N = 4 * d * m0 * m0 + 1; int nd = divs_small(N, D); ll m4 = 4 * d * m0;
      for (int i = 0; i < nd; i++) { ll g = D[i]; if (g % p == 0) continue;
        LL t = (LL)g * P + 1; if (t % m4) continue; ll M0 = (ll)(t / m4); if (M0 < m0 || (m0 + M0) % g) continue;
        ll as[2] = { m0, M0 };
        for (int s = 0; s < 2; s++) { ll a = as[s]; ll c = md(-(LL)4 * (a % P) % P * (a % P) % P * d, P); add(2, c);
          for (ll v = 0; v < nV; v++) if ((LL)V[v] * V[v] % P == c) add(3, V[v]); }
      }
    }
    // ad type (I1, II3A, I3A): ordered (x, y), centre -x/y; xy <= P²/2; A | P²(x+y), P | A
    {
      ll Lim = (ll)((LL)P * P / 2 + 1), R = 1; while ((LL)(R + 1) * (R + 1) <= Lim) R++;
      for (ll v = 0; v < nV; v++) { ll tau = V[v]; ll it = inv(tau, P);
        for (int cas = 0; cas < 2; cas++) for (ll m = 1; m <= R; m++) {
          if (m % p == 0) continue;
          // cas 0: x = m, y >= m with y ≡ -x/tau;  cas 1: y = m, x > m with x ≡ -tau*y  (centre -x/y ≡ tau)
          ll st = cas == 0 ? md(-(LL)m * it, P) : md(-(LL)m * tau, P); if (st == 0) st = P;
          ll lo = cas == 0 ? m : m + 1; if (st < lo) st += ((lo - st + P - 1) / P) * P;
          for (ll o = st; (LL)o * m <= Lim; o += P) {
            ll x = cas == 0 ? m : o, y = cas == 0 ? o : m;
            ll s = x + y; ll xy = x * y;
            ll fac[32]; int ex[32], nf = 0; ll t = s; while (t > 1) { ll q = spf[t]; int e = 0; while (t % q == 0) { t /= q; e++; } fac[nf] = q; ex[nf] = e; nf++; }
            int hasp = -1; for (int i = 0; i < nf; i++) if (fac[i] == p) hasp = i;
            if (hasp < 0) { fac[nf] = p; ex[nf] = 0; hasp = nf++; }
            ex[hasp] += j;
            ll nd = 1; D[0] = 1;
            for (int i = 0; i < nf; i++) { ll cur = nd, q = 1; for (int e = 1; e <= ex[i]; e++) { q *= fac[i]; for (ll z = 0; z < cur; z++) D[nd++] = D[z] * q; } }
            for (ll z = 0; z < nd; z++) { LL A = (LL)P * D[z]; if ((A + s) % xy) continue;
              ll mp = (ll)((A + s) / xy); if (mp % 4 || mp % p == 0) continue;
              LL dn = (LL)P * P * mp; if (dn % (4 * A)) continue; ll d = (ll)(dn / (4 * A)); ll a = (ll)(A / P);
              ll f = mp * x - 1, h = mp * y - 1; if ((LL)f * h != (LL)4 * a * a * d + 1) { fprintf(stderr, "ad check failed\n"); continue; }
              add(4, -f);
            }
          }
        }
      }
    }
    nU = 0; for (ll v = 0; v < nV; v++) if (!cov[V[v]]) U[nU++] = V[v];
    printf("level %d (mod %lld): %lld lifts, %lld covered (ab:-e %lld, ab:-1/e %lld, B %lld, I3B %lld, ad %lld), %lld survive\n",
      j, P, nV, nV - nU, hitsn[0], hitsn[1], hitsn[2], hitsn[3], hitsn[4], nU);
    if (j == J || nU < 40) { printf("  survivors:"); for (ll i = 0; i < nU && i < 40; i++) printf(" %lld", U[i]); printf("\n"); }
    fflush(stdout); free(tgt); free(cov); free(V);
    if (!nU) break;
  }
}
