/* zlists_check.c (Brief 46): independent bounded check of zlists.c.
 * Loops μ ≤ τ+1, k ≤ τ+1, a, c ≤ A (no use of the bounds (N) or b_bound) and solves (★) for b:
 *   b(4μkac − a − τc) = μ(a + c).
 * Prints, per τ, the sorted set of Z = (a+τc)/μ found.  Usage: ./zlists_check T A */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
int main(int argc, char **argv) {
  int T = atoi(argv[1]); ll A = atoll(argv[2]);
  char *seen = malloc(1 << 22);
  for (ll t = 1; t <= T; t++) {
    memset(seen, 0, 1 << 22);
    for (ll mu = 1; mu <= t + 1; mu++) for (ll k = 1; k <= t + 1; k++)
      for (ll a = 1; a <= A; a++) for (ll c = 1; c <= A; c++) {
        ll D = 4 * mu * k * a * c - a - t * c; if (D <= 0) continue;
        ll n = mu * (a + c); if (n < D) break; /* D grows with c */
        if (n % D) continue;
        if ((a + t * c) % mu) continue;
        seen[(a + t * c) / mu] = 1;
      }
    printf("tau %lld | Z", t);
    for (ll z = 0; z < (1 << 22); z++) if (seen[z]) printf(" %lld", z);
    printf(" |\n");
  }
}
