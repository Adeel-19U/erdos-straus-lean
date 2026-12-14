// tp.c -- the surface T_p = {(x,y,z) in N^3 : xyz = p + x + y} for primes p = 1 (mod 4), p < LIMIT.
// Checks:  |T_p| is odd (the swap x<->y has the single fixed point (1,1,p+2)),
//          the 2-adic classes of the points, the 'good' set G (points that give an Erdos-Straus solution),
//          and every good point is turned into an explicit decomposition 4/p = 1/X + 1/Y + 1/Z, verified exactly.
// Output: per-class statistics for all primes = 1 mod 4 and for the hard ones (Mordell's classes mod 840).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned long long u64; typedef __int128 i128;
static int *spf; static u64 LIM;

static int check(u64 p, i128 X, i128 Y, i128 Z) {            // 4XYZ == p (XY + YZ + ZX) ?
    if (X <= 0 || Y <= 0 || Z <= 0) return 0;
    // values stay far below 2^127 for p < 2^31
    return 4 * X * Y * Z == (i128)p * (X * Y + Y * Z + Z * X);
}

int main(int argc, char **argv) {
    LIM = argc > 1 ? strtoull(argv[1], 0, 10) : 1000000;
    u64 M = LIM + 4000;
    spf = calloc(M + 1, sizeof(int));
    for (u64 i = 2; i <= M; i++) if (!spf[i]) for (u64 j = i; j <= M; j += i) if (!spf[j]) spf[j] = (int)i;
    // statistics
    static long long cls[4][4][4];
    long long nprimes = 0, nhard = 0, even_T = 0, odd_G = 0, zeroG = 0, zeroG_hard = 0, bad_decomp = 0, good_checked = 0;
    long long g_mod4[4] = {0, 0, 0, 0}, g_mod4_hard[4] = {0, 0, 0, 0};     // (|G|/2) mod 4 ... store |G| mod 8 / 2
    long long gz_par[2] = {0, 0}, gz_par_hard[2] = {0, 0};                // (#unordered points with 4 | z) mod 2
    long long gx_par[2] = {0, 0}, gI_par[2] = {0, 0}, un_par[2] = {0, 0}, un_par_hard[2] = {0, 0};
    long long minG_hard = 1 << 30; u64 argminG = 0; double sumT = 0, sumG = 0;
    long long fixed_not_unique = 0;
    FILE *fz = fopen("zeroG.txt", "w");
    for (u64 p = 5; p < LIM; p += 4) {
        if (spf[p] != (int)p) continue;
        nprimes++;
        int r840 = (int)(p % 840);
        int hard = (r840 == 1 || r840 == 121 || r840 == 169 || r840 == 289 || r840 == 361 || r840 == 529);
        if (hard) nhard++;
        long long T = 0, G = 0, gz = 0, gx = 0, gI = 0, un = 0, fixedpts = 0;
        for (u64 x = 1; (x - 1) * (x - 1) <= p + 1; x++) {
            u64 n = p + x;
            // divisors of n
            static u64 divs[4096]; int nd = 1; divs[0] = 1;
            u64 m = n;
            while (m > 1) { u64 q = spf[m]; int e = 0; while (m % q == 0) { m /= q; e++; }
                int old = nd; u64 pw = 1;
                for (int j = 1; j <= e; j++) { pw *= q; for (int t = 0; t < old; t++) divs[nd++] = divs[t] * pw; } }
            for (int t = 0; t < nd; t++) {
                u64 y = divs[t];
                if (y < x) continue;
                if ((p + y) % x) continue;
                if ((p + x + y) % (x * y)) continue;
                u64 z = (p + x + y) / (x * y);
                int mult = (x == y) ? 1 : 2;
                if (x == y) fixedpts++;
                un++;
                T += mult;
                // ordered points (x,y,z) and (y,x,z)
                for (int o = 0; o < mult; o++) {
                    u64 a = o ? y : x, b = o ? x : y;
                    int ca = (int)(a & 3), cb = (int)(b & 3), cz = (int)(z & 3);
                    cls[ca][cb][cz]++;
                    int good = 0;
                    if (cz == 0) {                                   // Type II, c = 1: (a, b, d) = (x, y, z/4), e = x + y
                        good = 1; if (o == 0) gz++;
                        i128 d = z / 4;
                        if (!check(p, (i128)a * b * d, (i128)p * b * d, (i128)p * a * d)) bad_decomp++; else good_checked++;
                    }
                    if (ca == 0 && cb == 3) {                        // Type II, a = 1: (x,y,z) = (4d, e, c), b = e c - 1
                        good = 1; gx++;
                        i128 d = a / 4, e = b, c = z, bb = e * c - 1;
                        if (!check(p, bb * d, (i128)p * c * d, (i128)p * bb * c * d)) bad_decomp++; else good_checked++;
                    }
                    if (cb == 0 && ca == 3) { good = 1; gx++; }      // mirror image of the previous case
                    if (cb == 3 && cz == 3) {                        // Type I: (x,y,z) = (c, w, e), 4d = e w - 1, b = e c - 1
                        good = 1; gI++;
                        i128 c = a, w = b, e = z, d = (e * w - 1) / 4, bb = e * c - 1;
                        if ((e * w - 1) % 4 || !check(p, c * d, bb * c * d, (i128)p * bb * d)) bad_decomp++; else good_checked++;
                    }
                    if (ca == 3 && cz == 3 && !(cb == 3)) { good = 1; gI++; }   // mirror
                    if (good) G++;
                }
            }
        }
        if (fixedpts != 1) fixed_not_unique++;
        if (T % 2 == 0) even_T++;
        if (G % 2) odd_G++;
        sumT += T; sumG += G;
        g_mod4[(G / 2) & 3]++; gz_par[gz & 1]++; gx_par[(gx / 2) & 1]++; gI_par[(gI / 2) & 1]++; un_par[un & 1]++;
        if (G == 0) { zeroG++; fprintf(fz, "%llu %d\n", p, hard); }
        if (hard) { g_mod4_hard[(G / 2) & 3]++; gz_par_hard[gz & 1]++; un_par_hard[un & 1]++; if (G == 0) zeroG_hard++; if (G < minG_hard) { minG_hard = G; argminG = p; } }
    }
    fclose(fz);
    printf("primes p = 1 (mod 4) below %llu: %lld  (hard: %lld)\n", LIM, nprimes, nhard);
    printf("|T_p| even: %lld   swap fixed points != 1: %lld   |G| odd: %lld\n", even_T, fixed_not_unique, odd_G);
    printf("mean |T_p| = %.2f, mean |G| = %.2f\n", sumT / nprimes, sumG / nprimes);
    printf("primes with G empty: %lld (hard: %lld); min |G| over hard primes = %lld at p = %llu\n", zeroG, zeroG_hard, minG_hard, argminG);
    printf("explicit decompositions checked: %lld, failed: %lld\n", good_checked, bad_decomp);
    printf("(|G|/2) mod 4 : all %lld %lld %lld %lld | hard %lld %lld %lld %lld\n", g_mod4[0], g_mod4[1], g_mod4[2], g_mod4[3], g_mod4_hard[0], g_mod4_hard[1], g_mod4_hard[2], g_mod4_hard[3]);
    printf("#{x<=y, 4|z} mod 2 : all %lld %lld | hard %lld %lld\n", gz_par[0], gz_par[1], gz_par_hard[0], gz_par_hard[1]);
    printf("#{4|x, y=3 mod 4} mod 2 : %lld %lld ;  (#Type I ordered /2) mod 2 : %lld %lld\n", gx_par[0], gx_par[1], gI_par[0], gI_par[1]);
    printf("#unordered points mod 2 : all %lld %lld | hard %lld %lld\n", un_par[0], un_par[1], un_par_hard[0], un_par_hard[1]);
    printf("2-adic classes (x,y,z mod 4) that occur, with counts:\n");
    for (int a = 0; a < 4; a++) for (int b = 0; b < 4; b++) for (int c = 0; c < 4; c++) if (cls[a][b][c]) printf("  (%d,%d,%d): %lld\n", a, b, c, cls[a][b][c]);
    return 0;
}
