// d1.c -- the d = 1 Type II solutions  p + e = 4ab,  a + b = c e   (notes/fable-es.md, section 3.3).
//
//   d1 LIMIT [EULERQ=20000]
//
// Equivalent forms (all asserted for every solution found):
//   * the binary quadratic form [A, B, C] = [4ac-1, 4a, e] has discriminant -4p and A = -1 (mod B);
//   * (2a + sqrt(-p)) (2b + sqrt(-p)) = e (1 + 2c sqrt(-p));
//   * p = (ce)^2 - e - w^2 with w = b - a;   the CM point (-2a + i sqrt p)/A lies on the line x = -(1 + y/sqrt p)/(2c).
// Complete enumeration for every prime p = 1 (mod 4), p < LIMIT: a <= b forces a(4a-2) <= p; for each a the divisors
// A = -1 (mod 4a) of p + 4a^2 are listed (A = 4ac - 1, e = (p + 4a^2)/A, b = ce - a, kept if b >= a).
// Per prime: N1 = number of unordered solutions, and L = prod_{q <= EULERQ} (1 - chi(q)/q)^(-1), chi = (-4p/.), an
// approximation to L(1, chi_{-4p}) = pi h(-4p) / (2 sqrt p).   Output: d1-primes.tsv (p, hard, N1, L, least e), summary.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef __int128 i128;
static unsigned *spf;

int main(int argc, char **argv) {
    u64 LIM = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000;
    int EQ = argc > 2 ? atoi(argv[2]) : 20000;
    u64 M = 2 * LIM + 4 * (u64)sqrt((double)LIM) + 100;
    spf = calloc(M + 1, sizeof(unsigned));
    for (u64 i = 2; i <= M; i++) if (!spf[i]) { spf[i] = (unsigned)i; if (i * i <= M) for (u64 j = i * i; j <= M; j += i) if (!spf[j]) spf[j] = (unsigned)i; }
    // odd primes q <= EQ and their quadratic-residue tables
    int nq = 0; int *qs = malloc(sizeof(int) * (EQ + 1)); unsigned char **qr = malloc(sizeof(unsigned char *) * (EQ + 1));
    for (int q = 3; q <= EQ; q += 2) if (spf[q] == (unsigned)q) { qs[nq] = q; qr[nq] = calloc(q, 1); for (long long t = 1; t < q; t++) qr[nq][(t * t) % q] = 1; nq++; }
    FILE *fo = fopen("d1-primes.tsv", "w");
    long long np = 0, nh = 0, zero = 0, zeroh = 0, tot = 0, viol = 0; u64 lastzero = 0, lastzeroh = 0;
    FILE *fz = fopen("d1-none.txt", "w");
    for (u64 p = 5; p < LIM; p += 4) {
        if (spf[p] != p) continue;
        int r = (int)(p % 840); int hard = (r == 1 || r == 121 || r == 169 || r == 289 || r == 361 || r == 529);
        long long N1 = 0; u64 emin = 0;
        for (u64 a = 1; a * (4 * a - 2) <= p; a++) {
            u64 F = p + 4 * a * a, m = F; static u64 divs[8192]; int nd = 1; divs[0] = 1;
            while (m > 1) { u64 q = spf[m]; int e = 0; while (m % q == 0) { m /= q; e++; }
                int old = nd; u64 pw = 1;
                for (int j = 1; j <= e; j++) { pw *= q; for (int t = 0; t < old; t++) divs[nd++] = divs[t] * pw; } }
            for (int t = 0; t < nd; t++) {
                u64 A = divs[t];
                if ((A + 1) % (4 * a)) continue;
                u64 c = (A + 1) / (4 * a), e = F / A;
                if (c * e <= a) continue;
                u64 b = c * e - a;
                if (b < a) continue;
                // assertions
                i128 w = (i128)b - a;
                if (!(4 * (i128)a * b == (i128)p + e && a + b == c * e                              // the solution
                      && (i128)A * e - (i128)(2 * a) * (2 * a) == (i128)p                           // disc [A, 4a, e] = -4p
                      && (i128)(c * e) * (c * e) - e - w * w == (i128)p                             // p = (ce)^2 - e - w^2
                      && (e & 3) == 3)) viol++;
                // 4/p = 1/(ab) + 1/(acp) + 1/(bcp)
                { i128 X = (i128)a * b, Y = (i128)a * c * p, Z = (i128)b * c * p; if (4 * X * Y * Z != (i128)p * (X * Y + Y * Z + Z * X)) viol++; }
                N1++; if (!emin || e < emin) emin = e;
            }
        }
        double L = 1.0 / (1.0 - 0.0);                    // chi(2) = 0
        for (int i = 0; i < nq; i++) { int q = qs[i]; int pm = (int)(p % q); if (!pm) continue;
            int chi = (qr[i][pm] ? 1 : -1) * ((q & 3) == 1 ? 1 : -1);                 // (-4p/q) = (-1/q)(p/q)
            L /= (1.0 - (double)chi / q); }
        fprintf(fo, "%llu\t%d\t%lld\t%.5f\t%llu\n", p, hard, N1, L, emin);
        np++; tot += N1; if (hard) nh++;
        if (!N1) { zero++; lastzero = p; fprintf(fz, "%llu %d\n", p, hard); if (hard) { zeroh++; lastzeroh = p; } }
    }
    fclose(fo); fclose(fz);
    printf("primes p = 1 (mod 4) below %llu: %lld (hard %lld); d = 1 Type II solutions (a <= b): %lld; assertion failures: %lld\n", LIM, np, nh, tot, viol);
    printf("primes with no d = 1 solution: %lld (largest %llu); hard ones: %lld (largest %llu)\n", zero, lastzero, zeroh, lastzeroh);
    return 0;
}
