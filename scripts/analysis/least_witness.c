// Least Type I/II witness modulus W(n) = min 4ab over (a, b, e) with e | a + b, gcd(e, 4ab) = 1 and
// n = -e (mod 4ab) (Type II) or e n = -1 (mod 4ab) (Type I), for primes n in Mordell's six classes mod 840.
// Elsholtz-Tao Prop. 1.3 [paper]: a prime n has a solution iff such (a, b, e) exist.  Search guide only.
// usage: least_witness Nmax T > out.txt     (prints "n W" for every such prime n <= Nmax; W = 0 means W > 4T)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
static ll gcdl(ll a, ll b){ while (b){ ll t = a % b; a = b; b = t; } return a; }
static ll inv(ll a, ll m){ ll t = 0, nt = 1, r = m, nr = a % m; while (nr){ ll q = r / nr, x = t - q * nt; t = nt; nt = x; x = r - q * nr; r = nr; nr = x; } return r == 1 ? (t < 0 ? t + m : t) : -1; }
int main(int argc, char **argv){
  ll Nmax = atoll(argv[1]), T = atoll(argv[2]);
  // residues mod m = 4t, as bitsets
  uint64_t **bs = calloc(T + 1, sizeof *bs); ll cnt = 0;
  for (ll t = 1; t <= T; t++) { ll m = 4 * t; bs[t] = calloc(m / 64 + 1, 8);
    for (ll a = 1; a * a <= t; a++) { if (t % a) continue; ll b = t / a, s = a + b;
      for (ll e = 1; e <= s; e++) { if (s % e || gcdl(e, m) != 1) continue;
        ll r2 = ((-e) % m + m) % m; bs[t][r2 >> 6] |= 1ULL << (r2 & 63);
        ll ie = inv(e % m, m); ll r1 = (m - ie) % m; bs[t][r1 >> 6] |= 1ULL << (r1 & 63); cnt++; } } }
  fprintf(stderr, "%lld (a,b,e) triples\n", cnt);
  // sieve
  char *comp = calloc(Nmax + 1, 1); for (ll i = 2; i * i <= Nmax; i++) if (!comp[i]) for (ll k = i * i; k <= Nmax; k += i) comp[k] = 1;
  static const int mord[6] = {1, 121, 169, 289, 361, 529};
  for (ll n = 2; n <= Nmax; n++) { if (comp[n]) continue; int ok = 0; for (int i = 0; i < 6; i++) if (n % 840 == mord[i]) ok = 1; if (!ok) continue;
    ll W = 0; for (ll t = 1; t <= T; t++) { ll r = n % (4 * t); if (bs[t][r >> 6] >> (r & 63) & 1) { W = 4 * t; break; } }
    printf("%lld %lld\n", n, W); }
  return 0; }
