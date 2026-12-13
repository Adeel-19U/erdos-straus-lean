/* Brief 132 step 3, second method: segmented sieve over EVERY odd n in [lo, hi): exact sigma(n) (uint64) and
   psi(n) (long double), lists n with sigma >= 2n and psi >= 1 - 1e-9. No pruning at all. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef long double LD;
int main(int argc, char **argv) {
  uint64_t lo = strtoull(argv[1], 0, 10) | 1, hi = strtoull(argv[2], 0, 10); FILE *out = fopen(argv[3], "w");
  uint64_t sq = (uint64_t)sqrtl((LD)hi) + 2; char *c = calloc(sq + 1, 1); uint32_t *pr = malloc(4 * sq); long np = 0;
  for (uint64_t i = 3; i <= sq; i += 2) if (!c[i]) { pr[np++] = i; for (uint64_t j = i * i; j <= sq; j += 2 * i) c[j] = 1; }
  const uint64_t SEG = 1 << 22;  /* odd numbers per segment */
  uint64_t *rem = malloc(8 * SEG), *sig = malloc(8 * SEG); LD *P = malloc(sizeof(LD) * SEG), *S = malloc(sizeof(LD) * SEG);
  long long nout = 0, nab = 0;
  for (uint64_t base = lo; base < hi; base += 2 * SEG) {
    uint64_t cnt = (hi - base + 1) / 2; if (cnt > SEG) cnt = SEG;
    for (uint64_t t = 0; t < cnt; t++) { rem[t] = base + 2 * t; sig[t] = 1; P[t] = 1; S[t] = 0; }
    for (long k = 0; k < np; k++) {
      uint64_t p = pr[k]; if (p * p > base + 2 * cnt) break;
      uint64_t f = ((base + p - 1) / p) * p; if (!(f & 1)) f += p;   /* first odd multiple >= base */
      for (uint64_t m = f; m < base + 2 * cnt; m += 2 * p) {
        uint64_t t = (m - base) / 2, pe = 1, sp = 1;
        while (rem[t] % p == 0) { rem[t] /= p; pe *= p; sp += pe; }
        LD x = ((LD)pe - 1) / (((LD)p - 2) * pe + 1); P[t] *= 1 + x; S[t] += x; sig[t] *= sp;
      }
    }
    for (uint64_t t = 0; t < cnt; t++) {
      uint64_t n = base + 2 * t, m = rem[t];
      if (m > 1) { LD x = ((LD)m - 1) / (((LD)m - 2) * m + 1); P[t] *= 1 + x; S[t] += x; sig[t] *= (m + 1); }
      if (sig[t] >= 2 * n) { nab++; if (P[t] - S[t] - 1 >= 1 - 1e-9L) { fprintf(out, "%llu\n", (unsigned long long)n); nout++; } }
    }
  }
  fclose(out); fprintf(stderr, "odd non-deficient %lld, listed %lld\n", nab, nout); return 0;
}
