/* zlists.c (Brief 46): the exact Z-list of (★) and the exceptional primes, for τ = 1..T.
 *
 * (★)  4μk·abc = μa + μc + ab + τbc,  a, b, c, k, μ ≥ 1,  μ | a + τc,  Z = (a + τc)/μ.
 *
 * Enumeration (complete, see notes/zlists.md §1):
 *   m = min(a, c) satisfies 4μk·b·m ≤ 2μ + (τ+1)b                       (N)
 *   b ≤ μ(1 + 2a)          when a is the small variable (ABAll b_bound, l' = 1)
 *   b ≤ μ(1 + c + cτ)      when c is the small variable (b_bound, l' = τ)
 * For each (μ, k, x = m, b) allowed by these, case A (a = x) solves for c and case C (c = x)
 * solves for a; both are linear in the unknown.
 *
 * Exceptional primes E(τ): 2, the primes dividing τ, and every prime ℓ with ℓ^t (t ≥ 1) in the
 * Z-list (the hypothesis of TwoHard.abL_shape).
 *
 * Output (one line per τ):  tau <τ> | Z <list> | E <list> | W <Z:μ,k,a,b,c ...>
 * Usage: ./zlists T
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long ll;
#define MAXZ 4000000

static char *seen;
static ll wit[64][5]; /* unused placeholder */

typedef struct { ll Z, mu, k, a, b, c; } Sol;
static Sol *sols; static int nsols;

static void add(ll Z, ll mu, ll k, ll a, ll b, ll c) {
  if (Z >= MAXZ) { fprintf(stderr, "Z too big %lld\n", Z); exit(1); }
  if (!seen[Z]) { seen[Z] = 1; sols[nsols++] = (Sol){Z, mu, k, a, b, c}; }
}

static int check(ll t, ll mu, ll k, ll a, ll b, ll c) {
  __int128 L = (__int128)4 * mu * k * a * b * c;
  __int128 R = (__int128)mu * a + (__int128)mu * c + (__int128)a * b + (__int128)t * b * c;
  return L == R;
}

static int isprime(ll n) { if (n < 2) return 0; for (ll d = 2; d * d <= n; d++) if (n % d == 0) return 0; return 1; }

static int cmp(const void *x, const void *y) { ll a = ((Sol*)x)->Z, b = ((Sol*)y)->Z; return (a > b) - (a < b); }

int main(int argc, char **argv) {
  int T = argc > 1 ? atoi(argv[1]) : 13;
  seen = calloc(MAXZ, 1); sols = malloc(sizeof(Sol) * 100000);
  for (ll t = 1; t <= T; t++) {
    memset(seen, 0, MAXZ); nsols = 0;
    for (ll mu = 1; 4 * mu <= t + 1 + 2 * mu; mu++)
      for (ll k = 1; 4 * mu * k <= t + 1 + 2 * mu; k++)
        for (ll x = 1; 4 * mu * k * x <= t + 1 + 2 * mu; x++) {
          ll g = 4 * mu * k * x - t - 1;           /* (N): b·g ≤ 2μ */
          ll bN = g > 0 ? (2 * mu) / g : -1;        /* -1 = no bound from (N) */
          for (int cs = 0; cs < 2; cs++) {
            ll bmax = cs == 0 ? mu * (1 + 2 * x) : mu * (1 + x + x * t);
            if (bN >= 0 && bN < bmax) bmax = bN;
            for (ll b = 1; b <= bmax; b++) {
              ll a, c;
              if (cs == 0) { /* a = x: c(4μkxb − μ − τb) = μx + xb */
                ll D = 4 * mu * k * x * b - mu - t * b; if (D <= 0) continue;
                ll n = mu * x + x * b; if (n % D) continue;
                a = x; c = n / D;
              } else {       /* c = x: a(4μkxb − μ − b) = μx + τbx */
                ll D = 4 * mu * k * x * b - mu - b; if (D <= 0) continue;
                ll n = mu * x + t * b * x; if (n % D) continue;
                c = x; a = n / D;
              }
              if (a < 1 || c < 1 || !check(t, mu, k, a, b, c)) continue;
              if ((a + t * c) % mu) continue;
              add((a + t * c) / mu, mu, k, a, b, c);
            }
          }
        }
    qsort(sols, nsols, sizeof(Sol), cmp);
    /* exceptional primes */
    ll E[4096]; int nE = 0;
    #define ADDE(p) do { int f_ = 0; for (int i_ = 0; i_ < nE; i_++) if (E[i_] == (p)) f_ = 1; if (!f_) E[nE++] = (p); } while (0)
    ADDE(2);
    for (ll p = 2; p <= t; p++) if (t % p == 0 && isprime(p)) ADDE(p);
    for (int i = 0; i < nsols; i++) {
      ll Z = sols[i].Z, p = 0;
      for (ll d = 2; d <= Z; d++) if (Z % d == 0) { p = d; break; }
      if (!p) continue;
      ll r = Z; while (r % p == 0) r /= p;
      if (r == 1) ADDE(p);
    }
    for (int i = 0; i < nE; i++) for (int j = i + 1; j < nE; j++) if (E[j] < E[i]) { ll s = E[i]; E[i] = E[j]; E[j] = s; }
    printf("tau %lld | Z", t);
    for (int i = 0; i < nsols; i++) printf(" %lld", sols[i].Z);
    printf(" | E");
    for (int i = 0; i < nE; i++) printf(" %lld", E[i]);
    printf(" | W");
    for (int i = 0; i < nsols; i++) printf(" %lld:%lld,%lld,%lld,%lld,%lld", sols[i].Z, sols[i].mu, sols[i].k, sols[i].a, sols[i].b, sols[i].c);
    printf("\n");
  }
  return 0;
}
