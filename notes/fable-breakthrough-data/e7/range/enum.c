// enum.c -- all odd n in [LO, HI] with sigma(n) >= 2n and psi(n) >= 1 - 1e-9, psi = prod(1+x_i) - 1 - sum x_i,
// x_i = a_i/(q_i - a_i), q_i = p_i^{s_i}, a_i = (q_i - 1)/(p_i - 1).   (psi < 1 is the union bound after slab removal.)
// DFS over increasing odd primes; sound pruning: psi is increasing in every x_i and in the set of primes, and
// x(p, s) < 1/(p-2); at a node (n, next prime p) every extension has psi <= the value obtained by appending
// x = 1/(r-2) for r = p, p+2, p+4, ... as long as the running product stays <= HI.
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long double ld;
static u64 LO, HI; static int *pr, np; static int fp[40], fs[40]; static u64 cnt = 0;
static void dfs(u64 n, u128 sig, int k, int idx, ld prod, ld sum) {
    if (n >= LO && sig >= (u128)2 * n && prod - 1 - sum >= 1 - 1e-9L) {
        printf("%llu", n); for (int i = 0; i < k; i++) printf(" %d %d", fp[i], fs[i]); printf("\n"); cnt++;
    }
    for (int j = idx; ; j++) {
        if (j >= np) { fprintf(stderr, "prime table exhausted\n"); exit(1); }
        u64 p = pr[j];
        if ((u128)n * p > HI) break;
        ld P2 = prod, S2 = sum; u128 m = n; u64 r = p;
        while (m * r <= HI) { ld x = 1.0L / (r - 2); P2 *= 1 + x; S2 += x; m *= r; r += 2; }
        if (P2 - 1 - S2 < 1 - 1e-9L) break;
        u64 pe = 1; u128 sp = 1; int e = 0;
        while ((u128)n * pe * p <= HI) {
            pe *= p; sp += pe; e++; fp[k] = (int)p; fs[k] = e;
            ld a = (ld)(pe - 1) / (p - 1), x = a / (pe - a);
            dfs(n * pe, sig * sp, k + 1, j + 1, prod * (1 + x), sum + x);
        }
    }
}
int main(int c, char **v) {
    LO = strtoull(v[1], 0, 10); HI = strtoull(v[2], 0, 10); u64 M = 200000;
    char *s = calloc(M + 1, 1); pr = malloc(sizeof(int) * (M / 2 + 10)); np = 0;
    for (u64 i = 3; i <= M; i += 2) if (!s[i]) { pr[np++] = (int)i; for (u64 j = i * i; j <= M; j += 2 * i) s[j] = 1; }
    dfs(1, 1, 0, 0, 1, 0);
    fprintf(stderr, "[%llu, %llu]: %llu candidates\n", LO, HI, cnt);
    return 0;
}
