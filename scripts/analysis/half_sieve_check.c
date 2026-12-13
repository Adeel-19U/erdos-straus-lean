/* Brief 57: numerical guide for notes/half-sieve.md (a guide, never a proof).
 *
 * For hard primes p <= X (p mod 840 in {1,121,169,289,361,529}) and a fixed e = 3 (mod 4):
 *   N2 = (p+e)/4   (kind 2),   N1 = (e p + 1)/4   (kind 1).
 * Counts, separately for kind 2 and kind 1:
 *   res : every prime factor q of N has Jacobi (q/e) = +1           (the sieve's target set)
 *   now : N has no divisor pair a*b | N with e | a+b (no witness using e), by brute force
 *   bad : res but a witness exists (must be 0: Lemma A)
 * and prints res / (X / log(X)^{3/2}) at a few checkpoints.
 *
 * gcc -O2 -o half_sieve_check half_sieve_check.c -lm
 * ./half_sieve_check X e1 e2 ...
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>

static int jacobi(int64_t a, int64_t n) {           /* n odd positive */
  int s = 1; a %= n; if (a < 0) a += n;
  while (a) {
    while (!(a & 1)) { a >>= 1; int64_t r = n & 7; if (r == 3 || r == 5) s = -s; }
    int64_t t = a; a = n; n = t;
    if ((a & 3) == 3 && (n & 3) == 3) s = -s;
    a %= n;
  }
  return n == 1 ? s : 0;
}

static int *primes; static int np;

/* factor n (n < 2^62) by trial division; returns number of distinct primes */
static int factor(int64_t n, int64_t *pf, int *ex) {
  int k = 0;
  for (int i = 0; i < np && (int64_t)primes[i] * primes[i] <= n; i++) {
    int q = primes[i];
    if (n % q == 0) { pf[k] = q; ex[k] = 0; while (n % q == 0) { n /= q; ex[k]++; } k++; }
  }
  if (n > 1) { pf[k] = n; ex[k] = 1; k++; }
  return k;
}

/* is there a*b | N with e | a+b ?  enumerate divisors a, and divisors b of N/a */
static int has_witness(int64_t N, int64_t e) {
  int64_t pf[64]; int ex[64]; int k = factor(N, pf, ex);
  /* divisors of N */
  static int64_t div[1 << 16]; int nd = 1; div[0] = 1;
  for (int i = 0; i < k; i++) {
    int cur = nd; int64_t m = 1;
    for (int j = 1; j <= ex[i]; j++) { m *= pf[i]; for (int t = 0; t < cur; t++) div[nd++] = div[t] * m; }
  }
  /* a*b | N  <=>  b | N/a. residues of divisors mod e suffice: need a, b with a*b | N.
     Brute force over pairs (a, b) of divisors with a*b | N. */
  for (int i = 0; i < nd; i++) {
    int64_t a = div[i], M = N / a;
    for (int j = 0; j < nd; j++) {
      int64_t b = div[j];
      if (M % b == 0 && (a + b) % e == 0) return 1;
    }
  }
  return 0;
}

static int all_res(int64_t N, int64_t e) {
  int64_t pf[64]; int ex[64]; int k = factor(N, pf, ex);
  for (int i = 0; i < k; i++) if (jacobi(pf[i], e) != 1) return 0;
  return 1;
}

int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: %s X e...\n", argv[0]); return 1; }
  int64_t X = atoll(argv[1]);
  int ne = argc - 2; int64_t es[16]; for (int i = 0; i < ne; i++) es[i] = atoll(argv[2 + i]);
  /* primes up to sqrt(max N) */
  int64_t emax = 0; for (int i = 0; i < ne; i++) if (es[i] > emax) emax = es[i];
  int64_t L = (int64_t)sqrt((double)(emax * X + 1) / 4) + 2;
  if (L < 1000) L = 1000;
  char *c = calloc(L + 1, 1); primes = malloc(sizeof(int) * (L / 2 + 10)); np = 0;
  for (int64_t i = 2; i <= L; i++) if (!c[i]) { primes[np++] = i; for (int64_t j = i * i; j <= L; j += i) c[j] = 1; }
  free(c);
  /* sieve primes up to X */
  char *comp = calloc(X + 1, 1);
  for (int64_t i = 2; i * i <= X; i++) if (!comp[i]) for (int64_t j = i * i; j <= X; j += i) comp[j] = 1;
  static const int hard[6] = {1, 121, 169, 289, 361, 529};
  int64_t res2[16] = {0}, now2[16] = {0}, bad2[16] = {0}, res1[16] = {0}, now1[16] = {0}, bad1[16] = {0};
  int64_t nh = 0; int64_t next = 1000000;
  for (int64_t base = 0; base <= X; base += 840)
    for (int h = 0; h < 6; h++) {
      int64_t p = base + hard[h];
      if (p < 2 || p > X || comp[p]) continue;
      nh++;
      for (int i = 0; i < ne; i++) {
        int64_t e = es[i]; if (p == e) continue;
        int64_t N2 = (p + e) / 4, N1 = (e * p + 1) / 4;
        int r2 = all_res(N2, e), w2 = has_witness(N2, e);
        int r1 = all_res(N1, e), w1 = has_witness(N1, e);
        res2[i] += r2; now2[i] += !w2; bad2[i] += r2 && w2;
        res1[i] += r1; now1[i] += !w1; bad1[i] += r1 && w1;
      }
      if (p >= next) {
        double sc = p / pow(log((double)p), 1.5);
        printf("x=%-11lld hard=%-8lld", (long long)p, (long long)nh);
        for (int i = 0; i < ne; i++)
          printf(" | e=%lld k2 res=%lld now=%lld bad=%lld r/sc=%.4f k1 res=%lld now=%lld bad=%lld r/sc=%.4f",
                 (long long)es[i], (long long)res2[i], (long long)now2[i], (long long)bad2[i], res2[i] / sc,
                 (long long)res1[i], (long long)now1[i], (long long)bad1[i], res1[i] / sc);
        printf("\n"); fflush(stdout);
        next *= 10;
      }
    }
  {
    double sc = X / pow(log((double)X), 1.5);
    printf("x=%-11lld hard=%-8lld", (long long)X, (long long)nh);
    for (int i = 0; i < ne; i++)
      printf(" | e=%lld k2 res=%lld now=%lld bad=%lld r/sc=%.4f k1 res=%lld now=%lld bad=%lld r/sc=%.4f",
             (long long)es[i], (long long)res2[i], (long long)now2[i], (long long)bad2[i], res2[i] / sc,
             (long long)res1[i], (long long)now1[i], (long long)bad1[i], res1[i] / sc);
    printf("\n");
  }
  {
    double sc = X / pow(log((double)X), 1.5);
    printf("x=%-11lld hard=%-8lld", (long long)X, (long long)nh);
    for (int i = 0; i < ne; i++)
      printf(" | e=%lld k2 res=%lld now=%lld bad=%lld r/sc=%.4f k1 res=%lld now=%lld bad=%lld r/sc=%.4f",
             (long long)es[i], (long long)res2[i], (long long)now2[i], (long long)bad2[i], res2[i] / sc,
             (long long)res1[i], (long long)now1[i], (long long)bad1[i], res1[i] / sc);
    printf("\n");
  }
  return 0;
}
