// pent.c -- the pentagon friezes  T_n = {(x,y,z) in N^3 : x y z = n + x + y}  at scale (notes/fable-es.md, sections 1.1-1.3).
//
//   pent MODE LIMIT [PRIMEFILE_LIMIT]
//     MODE 0: every n = 1 (mod 4), 5 <= n < LIMIT
//     MODE 1: only n in Mordell's six classes mod 840 (1, 121, 169, 289, 361, 529)
//
// For every n the whole of T_n is enumerated (x <= y, divisors y of n + x; ordered points are counted twice when x != y).
// A point is GOOD when one of the five frieze entries y, x, u = xz-1, z, v = yz-1 is divisible by 4.  Every good point is
// turned into a decomposition 4/n = 1/X + 1/Y + 1/Z and verified with 128-bit integers.
// Output: summary on stdout; pent-nogood-MODE.txt (non-square n with no good point);
//         pent-primes-MODE.tsv (primes n < PRIMEFILE_LIMIT: n, hard, |T|, #good, then the 64 counts of (x,y,z) mod 4).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef unsigned long long u64; typedef __int128 i128;
static unsigned *spf;

static int check4(u64 n, i128 X, i128 Y, i128 Z) { return X > 0 && Y > 0 && Z > 0 && 4 * X * Y * Z == (i128)n * (X * Y + Y * Z + Z * X); }

int main(int argc, char **argv) {
    int mode = argc > 1 ? atoi(argv[1]) : 0;
    u64 LIM = argc > 2 ? strtoull(argv[2], 0, 10) : 1000000;
    u64 PLIM = argc > 3 ? strtoull(argv[3], 0, 10) : 0;
    u64 M = LIM + (u64)sqrt((double)LIM) + 100;
    spf = calloc(M + 1, sizeof(unsigned));
    for (u64 i = 2; i <= M; i++) if (!spf[i]) for (u64 j = i; j <= M; j += i) if (!spf[j]) spf[j] = (unsigned)i;
    static long long cls[4][4][4], cls_sq[4][4][4];
    long long cnt[3] = {0, 0, 0}, pts[3] = {0, 0, 0}, good[3] = {0, 0, 0}, nogood[3] = {0, 0, 0};   // 0 prime, 1 square, 2 other composite
    long long hardprimes = 0, hard_nogood = 0, dec_ok = 0, dec_bad = 0, viol = 0;
    long long type_z[3] = {0,0,0}, type_xy[3] = {0,0,0}, type_uv[3] = {0,0,0};
    long long p_no_z = 0, p_no_xy = 0, p_no_uv = 0, hp_no_z = 0, hp_no_xy = 0, hp_no_uv = 0;      // primes lacking each type
    u64 last_no_z = 0, last_no_xy = 0, last_no_uv = 0;
    long long minG_hard = 1LL << 60; u64 argminG = 0;
    char fn[64]; sprintf(fn, "pent-nogood-%d.txt", mode); FILE *fng = fopen(fn, "w");
    sprintf(fn, "pent-primes-%d.tsv", mode); FILE *fpr = PLIM ? fopen(fn, "w") : NULL;
    sprintf(fn, "pent-notype-%d.txt", mode); FILE *fnt = fopen(fn, "w");
    for (u64 n = 5; n < LIM; n += 4) {
        int r = (int)(n % 840);
        int hard = (r == 1 || r == 121 || r == 169 || r == 289 || r == 361 || r == 529);
        if (mode == 1 && !hard) continue;
        int isprime = (spf[n] == n);
        u64 s = (u64)sqrt((double)n); while (s * s > n) s--; while ((s + 1) * (s + 1) <= n) s++;
        int kind = isprime ? 0 : (s * s == n ? 1 : 2);
        long long T = 0, G = 0, gz = 0, gxy = 0, guv = 0, c64[64]; memset(c64, 0, sizeof c64);
        for (u64 x = 1; (x - 1) * (x - 1) <= n + 1; x++) {
            u64 m = n + x; static u64 divs[8192]; int nd = 1; divs[0] = 1;
            while (m > 1) { u64 q = spf[m]; int e = 0; while (m % q == 0) { m /= q; e++; }
                int old = nd; u64 pw = 1;
                for (int j = 1; j <= e; j++) { pw *= q; for (int t = 0; t < old; t++) divs[nd++] = divs[t] * pw; } }
            for (int t = 0; t < nd; t++) {
                u64 y = divs[t];
                if (y < x) continue;
                if ((n + y) % x) continue;
                if ((n + x + y) % (x * y)) continue;
                u64 z = (n + x + y) / (x * y);
                int mult = (x == y) ? 1 : 2;
                for (int o = 0; o < mult; o++) {
                    u64 a = o ? y : x, b = o ? x : y;                 // the ordered point (a, b, z)
                    u64 u = a * z - 1, v = b * z - 1;
                    // the five exchange relations
                    if (!((i128)b * u == (i128)a + n && (i128)u * v == (i128)n * z + 1 && (i128)v * a == (i128)b + n)) viol++;
                    T++; c64[(a & 3) * 16 + (b & 3) * 4 + (z & 3)]++;
                    int g = 0;
                    if ((z & 3) == 0) { g = 1; gz++; i128 d = z / 4;
                        if (check4(n, d * a * b, (i128)n * d * b, (i128)n * d * a)) dec_ok++; else dec_bad++; }
                    if ((a & 3) == 0) { g = 1; gxy++; i128 d = a / 4;
                        if (check4(n, d * v, (i128)z * n * d, (i128)z * n * d * v)) dec_ok++; else dec_bad++; }
                    if ((b & 3) == 0) { g = 1; gxy++; i128 d = b / 4;
                        if (check4(n, d * u, (i128)z * n * d, (i128)z * n * d * u)) dec_ok++; else dec_bad++; }
                    if ((u & 3) == 0) { g = 1; guv++; i128 d = u / 4;
                        if (check4(n, d * b, (i128)v * n * d, (i128)v * d * b)) dec_ok++; else dec_bad++; }
                    if ((v & 3) == 0) { g = 1; guv++; i128 d = v / 4;
                        if (check4(n, d * a, (i128)u * n * d, (i128)u * d * a)) dec_ok++; else dec_bad++; }
                    // 2-adic criterion
                    int c8 = (int)((((i128)(n + a + b) % 8) * (((i128)n * z + 1) % 8)) % 8 == 0);
                    if (c8 != g) viol++;
                    if (g) G++;
                }
            }
        }
        cnt[kind]++; pts[kind] += T; good[kind] += G; type_z[kind] += gz; type_xy[kind] += gxy; type_uv[kind] += guv;
        for (int i = 0; i < 64; i++) { if (kind == 1) cls_sq[i >> 4][(i >> 2) & 3][i & 3] += c64[i]; else cls[i >> 4][(i >> 2) & 3][i & 3] += c64[i]; }
        if (G == 0) { nogood[kind]++; if (kind != 1) fprintf(fng, "%llu %s hard=%d gcd210=%d T=%lld\n", n, kind ? "composite" : "prime", hard,
                                                           (int)((n % 3 == 0) * 3 + (n % 5 == 0) * 5 + (n % 7 == 0) * 7), T); }
        if (isprime) {
            if (hard) { hardprimes++; if (G == 0) hard_nogood++; if (G < minG_hard) { minG_hard = G; argminG = n; } }
            if (!gz) { p_no_z++; if (hard) hp_no_z++; last_no_z = n; }
            if (!gxy) { p_no_xy++; if (hard) hp_no_xy++; last_no_xy = n; }
            if (!guv) { p_no_uv++; if (hard) hp_no_uv++; last_no_uv = n; }
            if (!gz || !gxy || !guv) fprintf(fnt, "%llu hard=%d z=%lld xy=%lld uv=%lld\n", n, hard, gz, gxy, guv);
            if (fpr && n < PLIM) { fprintf(fpr, "%llu\t%d\t%lld\t%lld", n, hard, T, G); for (int i = 0; i < 64; i++) fprintf(fpr, "\t%lld", c64[i]); fprintf(fpr, "\n"); }
        }
    }
    fclose(fng); fclose(fnt); if (fpr) fclose(fpr);
    const char *nm[3] = {"primes", "odd squares", "other composites"};
    printf("mode %d, n = 1 (mod 4), n < %llu%s\n", mode, LIM, mode ? " (Mordell classes only)" : "");
    for (int k = 0; k < 3; k++)
        printf("%-17s: %9lld values, %12lld points, %12lld good (%.4f), values with no good point: %lld ; good by type: 4|z %lld, 4|x or y %lld, 4|u or v %lld\n",
               nm[k], cnt[k], pts[k], good[k], pts[k] ? (double)good[k] / pts[k] : 0.0, nogood[k], type_z[k], type_xy[k], type_uv[k]);
    printf("hard primes: %lld, with no good point: %lld; least number of good points on a hard prime: %lld (n = %llu)\n", hardprimes, hard_nogood, minG_hard, argminG);
    printf("primes with no point of type 4|z: %lld (hard %lld, largest %llu); none with 4|x or y: %lld (hard %lld, largest %llu); none with 4|u or v: %lld (hard %lld, largest %llu)\n",
           p_no_z, hp_no_z, last_no_z, p_no_xy, hp_no_xy, last_no_xy, p_no_uv, hp_no_uv, last_no_uv);
    printf("decompositions 4/n verified: %lld, failed: %lld; relation / 2-adic-criterion violations: %lld\n", dec_ok, dec_bad, viol);
    printf("classes (x,y,z) mod 4 on non-squares:\n");
    int ncl = 0;
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) if (cls[a][b][c]) { ncl++; printf("  (%d,%d,%d): %lld\n", a, b, c, cls[a][b][c]); }
    printf("  -> %d classes\nclasses (x,y,z) mod 4 on odd squares:\n", ncl);
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) if (cls_sq[a][b][c]) printf("  (%d,%d,%d): %lld\n", a, b, c, cls_sq[a][b][c]);
    return 0;
}
