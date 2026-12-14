// pent_exist.c -- existence of a GOOD pentagon point for every n = 1 (mod 4), lo <= n < hi  (notes/fable-es.md, sections 2.1 and 4).
//
//   pent_exist LO HI
//
// For each n the points (x, y, z) of T_n = {xyz = n + x + y} with x <= y are generated in increasing x (divisors y of n + x);
// the search stops at the first point with an entry of (y, x, xz-1, z, yz-1) divisible by 4.  If no point is good the whole of
// T_n has been enumerated (x up to sqrt(n+1)+1), so "no good point" is exact.  The decomposition 4/n = 1/X+1/Y+1/Z of the
// first good point is verified with 128-bit integers.
// With a third argument TYPES=1 the search continues until all three kinds of good point have been seen
//   kind z : 4 | z            (Type II with c = 1:  n = 4abd - a - b)
//   kind xy: 4 | x or 4 | y   (Type II with a = 1)
//   kind uv: 4 | u or 4 | v   (Type I  with a = 1)
// and the n lacking a kind are counted (exact: T_n is exhausted for them); primes lacking a kind go to pent_exist-notype.txt.
// Output: counts by kind of n, the histogram of the least x, and the list of non-squares with no good point.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef __int128 i128;
static unsigned short *spf;      // spf[m >> 1] = least prime factor of the odd number m if it is < 65536 and m is composite, else 0
static int check4(u64 n, i128 X, i128 Y, i128 Z) { return X > 0 && Y > 0 && Z > 0 && 4 * X * Y * Z == (i128)n * (X * Y + Y * Z + Z * X); }

int main(int argc, char **argv) {
    u64 LO = argc > 1 ? strtoull(argv[1], 0, 10) : 5, HI = argc > 2 ? strtoull(argv[2], 0, 10) : 1000000;
    int TYPES = argc > 3 ? atoi(argv[3]) : 0; FILE *ft = TYPES ? fopen("pent_exist-notype.txt", "w") : NULL;
    long long lack[3][3]; memset(lack, 0, sizeof lack); u64 lastlack[3][3]; memset(lastlack, 0, sizeof lastlack);
    if (LO < 5) LO = 5; while (LO % 4 != 1) LO++;
    u64 M = HI + (u64)sqrt((double)HI) + 100;
    // smallest prime factor for all m <= M (odd-only table would do; plain table is simpler)
    if (M >= 4294967296ULL) { fprintf(stderr, "HI too large for the 16-bit table\n"); return 1; }
    spf = calloc((M >> 1) + 2, sizeof(unsigned short));
    for (u64 i = 3; i * i <= M; i += 2) if (!spf[i >> 1]) for (u64 j = i * i; j <= M; j += 2 * i) if (!spf[j >> 1]) spf[j >> 1] = (unsigned short)i;
    long long cnt[3] = {0, 0, 0}, nogood[3] = {0, 0, 0}, bad_dec = 0;
    long long hist[8] = {0, 0, 0, 0, 0, 0, 0, 0};          // least x: 1, 2, 3-4, 5-8, 9-16, 17-64, 65-256, >256
    u64 maxx = 0, argmax = 0, maxx_p = 0, argmax_p = 0;
    for (u64 n = LO; n < HI; n += 4) {
        int isprime = (spf[n >> 1] == 0);
        u64 s = (u64)sqrt((double)n); while (s * s > n) s--; while ((s + 1) * (s + 1) <= n) s++;
        int kind = isprime ? 0 : (s * s == n ? 1 : 2);
        cnt[kind]++;
        u64 found = 0; int mask = 0;
        for (u64 x = 1; (x - 1) * (x - 1) <= n + 1 && (TYPES ? mask != 7 : !found); x++) {
            u64 m = n + x; static u64 divs[16384]; int nd = 1; divs[0] = 1;
            while (m > 1) { u64 q = (m & 1) ? (spf[m >> 1] ? spf[m >> 1] : m) : 2; int e = 0; while (m % q == 0) { m /= q; e++; }
                int old = nd; u64 pw = 1;
                for (int j = 1; j <= e; j++) { pw *= q; for (int t = 0; t < old; t++) divs[nd++] = divs[t] * pw; } }
            for (int t = 0; t < nd && (TYPES ? mask != 7 : !found); t++) {
                u64 y = divs[t];
                if (y < x) continue;
                if ((n + y) % x) continue;
                if ((n + x + y) % (x * y)) continue;
                u64 z = (n + x + y) / (x * y), u = x * z - 1, v = y * z - 1;
                int ok = -1;
                if ((z & 3) == 0) mask |= 1; if ((x & 3) == 0 || (y & 3) == 0) mask |= 2; if ((u & 3) == 0 || (v & 3) == 0) mask |= 4;
                if ((z & 3) == 0) { i128 d = z / 4; ok = check4(n, d * x * y, (i128)n * d * y, (i128)n * d * x); }
                else if ((x & 3) == 0) { i128 d = x / 4; ok = check4(n, d * v, (i128)z * n * d, (i128)z * n * d * v); }
                else if ((y & 3) == 0) { i128 d = y / 4; ok = check4(n, d * u, (i128)z * n * d, (i128)z * n * d * u); }
                else if ((u & 3) == 0) { i128 d = u / 4; ok = check4(n, d * y, (i128)v * n * d, (i128)v * d * y); }
                else if ((v & 3) == 0) { i128 d = v / 4; ok = check4(n, d * x, (i128)u * n * d, (i128)u * d * x); }
                if (ok == 0) bad_dec++;
                if (ok == 1 && !found) found = x;
            }
        }
        if (TYPES) for (int k = 0; k < 3; k++) if (!(mask >> k & 1)) { lack[kind][k]++; lastlack[kind][k] = n; if (kind == 0) fprintf(ft, "%llu lacks %s\n", n, k == 0 ? "z" : k == 1 ? "xy" : "uv"); }
        if (!found) { nogood[kind]++; if (kind != 1) printf("NO GOOD POINT: n = %llu (%s)\n", n, kind ? "composite" : "prime"); }
        else {
            int b = found == 1 ? 0 : found == 2 ? 1 : found <= 4 ? 2 : found <= 8 ? 3 : found <= 16 ? 4 : found <= 64 ? 5 : found <= 256 ? 6 : 7;
            hist[b]++;
            if (found > maxx) { maxx = found; argmax = n; }
            if (isprime && found > maxx_p) { maxx_p = found; argmax_p = n; }
        }
    }
    printf("n = 1 (mod 4), %llu <= n < %llu\n", LO, HI);
    printf("primes: %lld (no good point: %lld); odd squares: %lld (no good point: %lld); other composites: %lld (no good point: %lld)\n",
           cnt[0], nogood[0], cnt[1], nogood[1], cnt[2], nogood[2]);
    printf("least x of a good point (x <= y): 1: %lld, 2: %lld, 3-4: %lld, 5-8: %lld, 9-16: %lld, 17-64: %lld, 65-256: %lld, >256: %lld\n",
           hist[0], hist[1], hist[2], hist[3], hist[4], hist[5], hist[6], hist[7]);
    printf("largest least x: %llu at n = %llu; over primes: %llu at n = %llu\n", maxx, argmax, maxx_p, argmax_p);
    printf("failed decompositions: %lld\n", bad_dec);
    if (TYPES) { const char *nm[3] = {"primes", "odd squares", "other composites"}, *tn[3] = {"4|z (II, c=1)", "4|x or y (II, a=1)", "4|u or v (I, a=1)"};
        for (int kind = 0; kind < 3; kind++) for (int k = 0; k < 3; k++)
            printf("%s lacking kind %s: %lld (largest %llu)\n", nm[kind], tn[k], lack[kind][k], lastlack[kind][k]);
        fclose(ft); }
    return 0;
}
