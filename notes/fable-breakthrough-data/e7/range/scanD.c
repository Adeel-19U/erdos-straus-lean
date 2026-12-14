// scanD.c -- exact pass over candidate n (odd, sigma(n) >= 2n, psi(n) >= 1).
// For each n (stdin lines: n p1 s1 p2 s2 ...):
//   B0 : Theorem B, no enlargement           (exact: the load is in the Shearer region)
//   B1 : Theorem B, BFF's enlargement        (classes mod p1 * p_i^k, p1 the least prime, are replaced by classes mod p_i^k)
//   D  : Theorem D (first-digit fibres of the hub 3, tangent certificates), exact __int128 branch and bound
// Output: n, verdict in {B0, B1, D <nodes>, OPEN <reason>}.
// Exact membership in the Shearer region: add the blocks of one index set at a time (F is affine in each alpha_B,
// so each step is exact); the load is in the region iff F > 0 after every step.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef __int128 i128;
#define MAXK 11
#define MAXC 300000
#define MAXD 400

static int k, P[MAXK], S[MAXK];
static long long q[MAXK];
static int full;

static long long ipow(long long b, int e) { long long r = 1; while (e-- > 0) r *= b; return r; }

static void computeG(const i128 *alpha, i128 *G) {
    G[0] = 1;
    for (int Sx = 1; Sx <= full; Sx++) {
        int lo = Sx & -Sx, i = __builtin_ctz(lo), rest = Sx ^ lo;
        i128 v = ((i128)q[i] - alpha[lo]) * G[rest];
        for (int J = rest; J; J = (J - 1) & rest) { i128 al = alpha[J | lo]; if (al) v -= al * G[Sx ^ (J | lo)]; }
        G[Sx] = v;
    }
}

// exact: is the load 'tot' (blocks per index set) in the Shearer region?
static int in_region(const i128 *tot) {
    static i128 al[1 << MAXK], G[1 << MAXK];
    for (int B = 0; B <= full; B++) al[B] = 0;
    for (int B = 1; B <= full; B++) if (tot[B] > 0) {
        al[B] = tot[B];
        computeG(al, G);
        if (G[full] <= 0) return 0;
    }
    return 1;
}

// ---------- Theorem B on Z/n (coordinates = all primes) ----------
static int theoremB(int bff) {
    full = (1 << k) - 1;
    for (int i = 0; i < k; i++) q[i] = ipow(P[i], S[i]);
    static i128 tot[1 << MAXK];
    for (int B = 0; B <= full; B++) tot[B] = 0;
    int e[MAXK]; memset(e, 0, sizeof e);
    while (1) {
        int i = 0;
        while (i < k && e[i] == S[i]) { e[i] = 0; i++; }
        if (i == k) break;
        e[i]++;
        int sp = 0, cnt = 0;
        for (int j = 0; j < k; j++) if (e[j]) { sp |= 1 << j; cnt++; }
        int T = sp;
        if (bff && cnt == 2 && (sp & 1) && e[0] == 1) T = sp & ~1;
        i128 blk = 1;
        for (int j = 0; j < k; j++) if (T >> j & 1) blk *= q[j] / ipow(P[j], e[j]);
        tot[T] += blk;
    }
    return in_region(tot);
}

// ---------- Theorem D (hub 3 = P[0]) ----------
static int nb, ns;
static int smask[MAXC]; static long long sblk[MAXC];
static int assigned[MAXC], byorder[MAXC];
static long long nodes, maxnodes;
static int maxdepth;
static i128 Gst[2][MAXD][1 << MAXK];

static int rec(i128 *a1, i128 *a2, i128 *U, i128 F1, i128 F2, int alive1, int alive2, int depth) {
    nodes++;
    if (depth > maxdepth) maxdepth = depth;
    if (nodes > maxnodes || depth >= MAXD - 1) return -1;
    if (!alive1 && !alive2) return 0;
    if (!alive1 || !alive2) {
        static i128 tot[1 << MAXK];
        i128 *src = alive1 ? a1 : a2;
        for (int B = 0; B <= full; B++) tot[B] = src[B] + U[B];
        // src is in the region; exact test for src + U: add U index set by index set
        static i128 al[1 << MAXK], G[1 << MAXK];
        memcpy(al, src, sizeof(i128) * (full + 1));
        for (int B = 1; B <= full; B++) if (U[B] > 0) { al[B] += U[B]; computeG(al, G); if (G[full] <= 0) return 0; }
        return 1;
    }
    i128 *G1 = Gst[0][depth], *G2 = Gst[1][depth];
    computeG(a1, G1); computeG(a2, G2);
    double f1 = (double)F1, f2 = (double)F2;
    static double th[3000]; int nt = 0;
    for (int g = 0; g <= 64; g++) th[nt++] = g / 64.0;
    for (int B = 1; B <= full; B++) if (U[B] > 0) {
        double x = (double)G1[full ^ B], y = (double)G2[full ^ B];
        if (x + y > 0 && nt < 2999) th[nt++] = y / (x + y);
    }
    double bestf = -1e300, bestth = 0.5;
    for (int t = 0; t < nt; t++) {
        double thv = th[t], s = thv * f1 + (1 - thv) * f2;
        for (int B = 1; B <= full; B++) if (U[B] > 0) {
            double x = thv * (double)G1[full ^ B], y = (1 - thv) * (double)G2[full ^ B];
            s -= (double)U[B] * (x > y ? x : y);
        }
        if (s > bestf) { bestf = s; bestth = thv; }
    }
    if (bestf > 0) {
        long long b = 1 << 16, a = (long long)llround(bestth * b);
        if (a < 0) a = 0; if (a > b) a = b;
        i128 lhs = 0, rhs = (i128)a * F1 + (i128)(b - a) * F2;
        for (int B = 1; B <= full; B++) if (U[B] > 0) {
            i128 x = (i128)a * G1[full ^ B], y = (i128)(b - a) * G2[full ^ B];
            lhs += U[B] * (x > y ? x : y);
        }
        if (lhs < rhs) return 1;
    }
    int c = -1;
    {
        double th2 = f2 / (f1 + f2);
        static long long topblk[1 << MAXK]; static int topcls[1 << MAXK];
        for (int B = 1; B <= full; B++) { topblk[B] = 0; topcls[B] = -1; }
        for (int j = 0; j < ns; j++) { int cc = byorder[j]; if (!assigned[cc] && topcls[smask[cc]] < 0) { topcls[smask[cc]] = cc; topblk[smask[cc]] = sblk[cc]; } }
        int bestB = 0; double bestc = -1;
        for (int B = 1; B <= full; B++) if (topcls[B] >= 0) {
            double x = th2 * (double)G1[full ^ B], y = (1 - th2) * (double)G2[full ^ B];
            double m = (double)topblk[B] * (x < y ? x : y);
            if (m > bestc) { bestc = m; bestB = B; }
        }
        if (!bestB) return 1;
        c = topcls[bestB];
    }
    i128 c1 = (i128)sblk[c] * G1[full ^ smask[c]], c2 = (i128)sblk[c] * G2[full ^ smask[c]];
    U[smask[c]] -= sblk[c];
    assigned[c] = 1; a1[smask[c]] += sblk[c];
    int r = rec(a1, a2, U, F1 - c1, F2, (F1 - c1) > 0, alive2, depth + 1);
    a1[smask[c]] -= sblk[c];
    if (r == 1) {
        assigned[c] = 2; a2[smask[c]] += sblk[c];
        r = rec(a1, a2, U, F1, F2 - c2, alive1, (F2 - c2) > 0, depth + 1);
        a2[smask[c]] -= sblk[c];
    }
    assigned[c] = 0; U[smask[c]] += sblk[c];
    return r;
}

static int cmpcls(const void *x, const void *y) {
    int a = *(const int *)x, b = *(const int *)y;
    if (sblk[a] != sblk[b]) return sblk[a] > sblk[b] ? -1 : 1;
    return a - b;
}

// returns 1 certified, 0 not certified, -1 node limit, -2 base not in region, -3 too many classes
static int theoremD(void) {
    int s0 = S[0];
    q[0] = ipow(3, s0 - 1);
    for (int i = 1; i < k; i++) q[i] = ipow(P[i], S[i]);
    full = (1 << k) - 1;
    static i128 base[1 << MAXK], a1[1 << MAXK], a2[1 << MAXK], U[1 << MAXK], G[1 << MAXK];
    for (int B = 0; B <= full; B++) base[B] = U[B] = 0;
    int e[MAXK]; memset(e, 0, sizeof e);
    nb = ns = 0;
    while (1) {
        int sp = 0; long long blk = 1;
        for (int j = 1; j < k; j++) if (e[j]) { sp |= 1 << j; blk *= q[j] / ipow(P[j], e[j]); }
        if (sp) { base[sp] += blk; nb++; }
        for (int t = 1; t <= s0; t++) {
            if (t == 1 && !sp) continue;
            if (ns >= MAXC) return -3;
            smask[ns] = sp | (t >= 2 ? 1 : 0);
            sblk[ns] = blk * (t >= 2 ? q[0] / ipow(3, t - 1) : 1);
            assigned[ns] = 0;
            ns++;
        }
        int i = 1;
        while (i < k && e[i] == S[i]) { e[i] = 0; i++; }
        if (i == k) break;
        e[i]++;
    }
    if (!in_region(base)) return -2;
    for (int c = 0; c < ns; c++) { byorder[c] = c; U[smask[c]] += sblk[c]; }
    qsort(byorder, ns, sizeof(int), cmpcls);
    memcpy(a1, base, sizeof(i128) * (full + 1)); memcpy(a2, base, sizeof(i128) * (full + 1));
    computeG(base, G);
    nodes = 0; maxdepth = 0;
    return rec(a1, a2, U, G[full], G[full], 1, 1, 0);
}

int main(int argc, char **argv) {
    maxnodes = argc > 1 ? atoll(argv[1]) : 2000000;
    char line[1024];
    long long cB0 = 0, cB1 = 0, cD = 0, cOpen = 0, tot = 0;
    while (fgets(line, sizeof line, stdin)) {
        char *p = line; unsigned long long n = strtoull(p, &p, 10);
        k = 0;
        while (1) { long a = strtol(p, &p, 10); if (!a) break; P[k] = (int)a; S[k] = (int)strtol(p, &p, 10); k++; if (k >= MAXK) break; }
        if (!k) continue;
        tot++;
        if (k >= MAXK) { printf("%llu OPEN too-many-primes\n", n); cOpen++; continue; }
        if (theoremB(0)) { printf("%llu B0\n", n); cB0++; continue; }
        if (theoremB(1)) { printf("%llu B1\n", n); cB1++; continue; }
        if (P[0] != 3) { printf("%llu OPEN not-divisible-by-3\n", n); cOpen++; continue; }
        if (maxnodes == 0) { printf("%llu NEEDD\n", n); cOpen++; continue; }
        int r = theoremD();
        if (r == 1) { printf("%llu D %lld\n", n, nodes); cD++; }
        else { printf("%llu OPEN %s %lld\n", n, r == 0 ? "adversary" : (r == -1 ? "nodelimit" : (r == -2 ? "base" : "classes")), nodes); cOpen++; }
        fflush(stdout);
    }
    fprintf(stderr, "total %lld : B0 %lld, B1 %lld, D %lld, OPEN %lld\n", tot, cB0, cB1, cD, cOpen);
    return 0;
}
