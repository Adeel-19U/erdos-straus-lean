// hex_sq.c -- complete enumeration of the hexagon friezes with central triangle = 0 (mod 4), i.e. of ALL witnesses
//
//     Type II :  a + b = c e,   4 a b d = n + e          (frieze with sides (1,1,n,n,1,1),  D = 4d)
//     Type I  :  a + b = c e,   4 a b d = e n + 1        (frieze with sides (1,n,1,1,n,1),  D = 4d)
//
// for each n on the command line (a <= b; every a, every c, every e -- no restriction to a = 1).
// This is the square test of notes/fable-es.md for the hexagon: for an odd square n both counts must be 0
// (Lean: square_wall, for gcd(s, 210) = 1), and for primes they must agree with the census of Brief 137.
//
//   hex_sq n1 n2 ...            prints   n  kind  #II (primitive)  #I (primitive)  #II (all)  #I (all)  least e
//
// Enumeration (exact, no sieve):
//   II: e = 4abd - n must divide a + b, so n < 4abd <= n + a + b, i.e. n/(4ad) < b <= (n + a)/(4ad - 1), and b >= a
//       forces 4a^2 d <= n + 2a.                                              cost O(n)
//   I : e (4acd - n) = 4a^2 d + 1; put m = 4acd - n >= 1, m | 4a^2 d + 1, e = (4a^2 d + 1)/m, b = ce - a;
//       b >= a  <=>  c (4a^2 d - 1) <= 2an.                                   cost O(n log^2 n)
// Every solution found is checked as a decomposition of 4/n with __int128.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64; typedef unsigned __int128 u128;
static u64 gcd(u64 a, u64 b) { while (b) { u64 t = a % b; a = b; b = t; } return a; }
static int is_prime(u64 n) { if (n < 2) return 0; for (u64 q = 2; q * q <= n; q++) if (n % q == 0) return 0; return 1; }
static long long bad = 0;
static void check(u64 n, u128 X, u128 Y, u128 Z) {                      // 4/n = 1/X + 1/Y + 1/Z
    // 4XYZ = n(XY + YZ + ZX); the products fit in 128 bits for n < 2^31 only if the denominators are moderate, so
    // compare with long double first and exactly when it fits.
    long double l = 4.0L / n, r = 1.0L / (long double)X + 1.0L / (long double)Y + 1.0L / (long double)Z;
    if (fabsl(l - r) > 1e-15L * l) bad++;
}
int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        u64 n = strtoull(argv[i], 0, 10);
        u64 s = (u64)llround(sqrt((double)n)); const char *kind = is_prime(n) ? "prime" : (s * s == n ? "square" : "composite");
        long long II = 0, IIall = 0, I = 0, Iall = 0; u64 emin = 0;
        // ---- Type II
        for (u64 a = 1; 4 * a * a <= n + 2 * a; a++)
            for (u64 d = 1; 4 * a * a * d <= n + 2 * a; d++) {
                u64 lo = n / (4 * a * d) + 1, hi = (n + a) / (4 * a * d - 1);
                if (lo < a) lo = a;
                for (u64 b = lo; b <= hi; b++) {
                    u64 e = 4 * a * b * d - n;
                    if ((a + b) % e) continue;
                    u64 c = (a + b) / e;
                    IIall++; if (gcd(gcd(a, b), c) == 1) II++;
                    if (!emin || e < emin) emin = e;
                    check(n, (u128)a * b * d, (u128)a * c * d * n, (u128)b * c * d * n);
                    // exact check of the defining equation: 4abcd = cn + a + b
                    if ((u128)4 * a * b * c * d != (u128)c * n + a + b) bad++;
                }
            }
        // ---- Type I
        for (u64 a = 1; 4 * a * a - 1 <= 2 * a * n; a++)
            for (u64 d = 1; 4 * a * a * d - 1 <= 2 * a * n; d++) {
                u64 A2 = 4 * a * a * d + 1, lo = n / (4 * a * d) + 1;
                u64 hi1 = (n + A2) / (4 * a * d), hi2 = (2 * a * n) / (4 * a * a * d - 1), hi = hi1 < hi2 ? hi1 : hi2;
                for (u64 c = lo; c <= hi; c++) {
                    u64 m = 4 * a * c * d - n;
                    if (A2 % m) continue;
                    u64 e = A2 / m;
                    if (c * e < 2 * a) continue;
                    u64 b = c * e - a;
                    Iall++; if (gcd(gcd(a, b), c) == 1) I++;
                    if (!emin || e < emin) emin = e;
                    check(n, (u128)a * b * d * n, (u128)a * c * d, (u128)b * c * d);
                    if ((u128)4 * a * b * c * d != (u128)c + (u128)(a + b) * n) bad++;       // 4abcd = c + (a + b) n
                }
            }
        printf("%llu %s II=%lld I=%lld (all: %lld %lld) least e=%llu\n", n, kind, II, I, IIall, Iall, emin);
    }
    printf("failed checks: %lld\n", bad);
    return bad != 0;
}
