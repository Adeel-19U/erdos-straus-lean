/* Brief 132 step 3: independent enumerator (written from the definitions, not from enum_psi.c).
   Lists every odd n in [lo, hi) with sigma(n) >= 2n (exact, integer) and BFF I psi(n) >= 1 - 1e-9 (long double;
   the exact test psi >= 1 is done afterwards in Python with Fractions on every listed n).
   psi(n) = prod(1+x_i) - sum x_i - 1,  x_i = (p^s - 1)/((p-2)p^s + 1)  for p^s || n.
   DFS over factorisations p1^e1 p2^e2 ... with p1 < p2 < ... odd primes. Pruning (sound, see thmB-audit.md §3):
   any extension of a node by primes > P, with total n < hi, has psi and sigma(n)/n bounded above by adding the
   consecutive primes after P (each with infinite exponent: x = 1/(q-2), abundancy q/(q-1)) while their product
   stays within hi/n. The child bound is monotone decreasing in the next prime q, so the q-loop stops at the first
   q whose bound fails. Margins 1e-9.  Also: mode "brute" checks every odd n < hi directly by trial division.  */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long double LD;
static uint32_t *pr; static long np; static uint64_t LO, HI; static long long nout = 0, nodes = 0;
static FILE *out; static const LD EPS = 1e-9L;

static void sieve(uint32_t lim) {
  char *c = calloc(lim + 1, 1); pr = malloc(sizeof(uint32_t) * (lim / 2 + 10)); np = 0;
  for (uint64_t i = 3; i <= lim; i += 2) if (!c[i]) { pr[np++] = i; for (uint64_t j = i * i; j <= lim; j += 2 * i) c[j] = 1; }
  free(c);
}
/* upper bounds on (psi, abundancy) over all extensions by primes with index >= k, budget B (= max cofactor) */
static int hopeless(LD prod, LD sum, LD ab, long k, uint64_t B) {
  LD P = prod, S = sum, A = ab; uint64_t b = B;
  long j;
  for (j = k; j < np && pr[j] <= b; j++) { LD q = pr[j], x = 1.0L / (q - 2); P *= 1 + x; S += x; A *= q / (q - 1); b /= pr[j]; }
  if (j >= np && b > pr[np - 1]) { fprintf(stderr, "prime table too short in bound\n"); exit(3); }
  return (P - S - 1 < 1 - EPS) || (A < 2 - EPS);
}
static void dfs(uint64_t n, uint64_t sig, LD prod, LD sum, LD ab, long k) {
  nodes++;
  if (n >= LO && sig >= 2 * n && prod - sum - 1 >= 1 - EPS) { fprintf(out, "%llu\n", (unsigned long long)n); nout++; }
  for (long j = k; ; j++) {
    if (j >= np) { fprintf(stderr, "prime table exhausted at n=%llu\n", (unsigned long long)n); exit(2); }
    uint64_t q = pr[j];
    if (n * q >= HI) break;
    LD x = 1.0L / ((LD)q - 2);
    if (hopeless(prod * (1 + x), sum + x, ab * ((LD)q / (q - 1)), j + 1, (HI - 1) / (n * q))) break;  /* monotone in q */
    uint64_t pe = 1, sp = 1;
    for (int e = 1; ; e++) {
      if (n * pe * q >= HI) break;
      pe *= q; sp += pe;
      LD xe = ((LD)pe - 1) / (((LD)q - 2) * pe + 1);
      dfs(n * pe, sig * sp, prod * (1 + xe), sum + xe, ab * ((LD)sp / pe), j + 1);
    }
  }
}
int main(int argc, char **argv) {
  LO = strtoull(argv[1], 0, 10); HI = strtoull(argv[2], 0, 10); uint32_t lim = strtoul(argv[3], 0, 10);
  out = fopen(argv[4], "w"); sieve(lim);
  if (argc > 5 && !strcmp(argv[5], "brute")) {            /* direct check of every odd n in [LO,HI) */
    for (uint64_t n = (LO | 1); n < HI; n += 2) {
      uint64_t m = n, sig = 1; LD prod = 1, sum = 0;
      for (long j = 0; j < np && (uint64_t)pr[j] * pr[j] <= m; j++) {
        uint64_t q = pr[j]; if (m % q) continue;
        uint64_t pe = 1, sp = 1; while (m % q == 0) { m /= q; pe *= q; sp += pe; }
        LD xe = ((LD)pe - 1) / (((LD)q - 2) * pe + 1); prod *= 1 + xe; sum += xe; sig *= sp;
      }
      if (m > 1) { LD xe = ((LD)m - 1) / (((LD)m - 2) * m + 1); prod *= 1 + xe; sum += xe; sig *= (m + 1); }
      if (sig >= 2 * n && prod - sum - 1 >= 1 - EPS) { fprintf(out, "%llu\n", (unsigned long long)n); nout++; }
    }
  } else dfs(1, 1, 1, 0, 1, 0);
  fclose(out); fprintf(stderr, "listed %lld nodes %lld\n", nout, nodes); return 0;
}
