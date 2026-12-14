// bb2.c -- Theorem D certificates: first-digit fibres of the hub 3 + tangent (Lemma L) tests, exact __int128 arithmetic.
//
// N = 3^s * M.  The class mod 3 is taken to be 0 (mod 3).  For v = 1, 2 the fibre {x = v mod 3} is Z/(N/3) with
// coordinates  0: Z/3^(s-1),  i: Z/p_i^{s_i}.   Classes with 3 !| m ("base") meet both fibres; a class with 3 | m
// ("splittable") lies in one fibre, where it is a class mod m/3.
// Blocks: a class mod prod p_i^{t_i} in a fibre has index set B = {i : t_i > 0} and prod_{i in B} q_i / p_i^{t_i} blocks.
// G[S](alpha) = sum over families pi of pairwise disjoint nonempty subsets of S of
//               (-1)^{|pi|} prod_{B in pi} alpha_B prod_{i in S, i not in pi} q_i          (so F = G[V]).
// Lemma L: load u0 in the Shearer region, extra classes X; if F(u0) - sum_tau blocks(tau) G[V\B_tau](u0) > 0 then u0+X
// is in the Shearer region.
// Node (undecided blocks U_B per index set, fibre loads a1, a2 in the Shearer region, F1, F2 > 0):
//   pass if for some integers 0 <= a <= b:   sum_B U_B * max(a c1_B, (b-a) c2_B) < a F1 + (b-a) F2,  c_v,B = G_v[V\B].
//   if a fibre is dead (not in the Shearer region), the other one must stay in the region with ALL undecided classes.
//
// LIMIT MODE (this file): the system with ALL exponents infinite (every {3, p_1, ...}-smooth modulus).
// Units are scaled: coordinate i has size q'_i = (p_i - 1) p_i^{s_i} (hub': 2 * 3^a), a class with exponents t on its
// index set B has  prod_{i in B} (p_i - 1) p_i^{s_i - t_i}  scaled blocks, and the classes with some exponent above the
// cap are lumped, per index set, into a 'tail' = (total weight) - (weight of the real classes), an integer:
//   index set K (hub' not in K):   prod p_i^{s_i} - prod (p_i^{s_i} - 1)       (base tail, and the same splittable tail)
//   index set {hub'} + K:          3^a prod p_i^{s_i} - (3^a - 1) prod (p_i^{s_i} - 1)
// Tails are never branched on: they stay undecided, and a node passes only if the theta test passes with them.
// G is homogeneous of degree one in each coordinate, so the scaling changes nothing.
// usage: ./bbL k 3 a p1 s1 ... [-maxnodes n] [-quiet]      (a = cap on the hub' depth, s_i = caps)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

typedef __int128 i128;
#define MAXK 10
#define MAXC 200000
#define MAXDEPTH 4000

static int k, P[MAXK], S[MAXK];
static long long q[MAXK];
static int full;
static int nb, ns;
static int bmask[MAXC]; static i128 bblk[MAXC];
static int sE[MAXC][MAXK];              // (t, e_1..e_{k-1}) original exponents, t = v_3(m) >= 1
static int smask[MAXC]; static i128 sblk[MAXC];
static int assigned[MAXC];
static int byorder[MAXC];               // classes sorted by decreasing blocks within each mask (for branching)
static long long nodes = 0, leaves = 0, maxnodes = 4000000000LL; static int maxdepth = 0;
static FILE *emit = NULL;
static int path_c[MAXDEPTH], path_f[MAXDEPTH];
static long long minmod = 2;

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

static void emit_leaf(int depth, const char *type, long long a, long long b) {
    (void)depth;
    if (!emit) return;
    if (type[0] == 'T') fprintf(emit, "T %lld %lld\n", a, b); else fprintf(emit, "%s\n", type);
}

static i128 Gst[2][1100][1 << MAXK];

static int rec(i128 *a1, i128 *a2, i128 *U, i128 F1, i128 F2, int alive1, int alive2, int depth) {
    nodes++;
    if (depth > maxdepth) maxdepth = depth;
    if (nodes > maxnodes || depth >= 1099) return -1;
    if (!alive1 && !alive2) return 0;
    if (!alive1 || !alive2) {
        // the surviving fibre gets every undecided class; exact membership test, one class at a time
        i128 al[1 << MAXK]; memcpy(al, alive1 ? a1 : a2, sizeof(i128) * (full + 1));
        i128 G[1 << MAXK];
        for (int c = 0; c < ns; c++) if (!assigned[c]) {
            al[smask[c]] += sblk[c];
            computeG(al, G);
            if (G[full] <= 0) return 0;
        }
        leaves++; emit_leaf(depth, alive1 ? "A1" : "A2", 0, 0);
        return 1;
    }
    int cbr = -1;
    i128 *G1 = Gst[0][depth], *G2 = Gst[1][depth];
    computeG(a1, G1); computeG(a2, G2);
    double f1 = (double)F1, f2 = (double)F2;
    // candidate thetas
    double th[1200]; int nt = 0;
    for (int g = 0; g <= 64; g++) th[nt++] = g / 64.0;
    for (int B = 1; B <= full; B++) if (U[B] > 0) {
        double x = (double)G1[full ^ B], y = (double)G2[full ^ B];
        if (x + y > 0 && nt < 1199) th[nt++] = y / (x + y);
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
        if (lhs < rhs) { leaves++; emit_leaf(depth, "T", a, b); return 1; }
    }
    // branching class: the undecided class with the largest contested amount  blocks * min(theta c1_B, (1-theta) c2_B)
    {
        double th2 = f2 / (f1 + f2);
        static i128 topblk[1 << MAXK]; static int topcls[1 << MAXK];
        for (int B = 1; B <= full; B++) { topblk[B] = 0; topcls[B] = -1; }
        for (int j = 0; j < ns; j++) { int cc = byorder[j]; if (!assigned[cc] && topcls[smask[cc]] < 0) { topcls[smask[cc]] = cc; topblk[smask[cc]] = sblk[cc]; } }
        int bestB = 0; double bestc = -1;
        for (int B = 1; B <= full; B++) if (topcls[B] >= 0) {
            double x = th2 * (double)G1[full ^ B], y = (1 - th2) * (double)G2[full ^ B];
            double m = (double)topblk[B] * (x < y ? x : y);
            if (m > bestc) { bestc = m; bestB = B; }
        }
        if (!bestB) return 0;                                      // only tails are left and the test failed
        cbr = topcls[bestB];
    }
    int c = cbr;
    i128 c1 = (i128)sblk[c] * G1[full ^ smask[c]], c2 = (i128)sblk[c] * G2[full ^ smask[c]];
    U[smask[c]] -= sblk[c];
    if (emit) fprintf(emit, "B %d\n", c);
    assigned[c] = 1; a1[smask[c]] += sblk[c];
    int r = rec(a1, a2, U, F1 - c1, F2, (F1 - c1) > 0, alive2, depth + 1);
    a1[smask[c]] -= sblk[c];
    if (r != 1) { if (r == -1) assigned[c] = 0; U[smask[c]] += sblk[c]; return r; }
    assigned[c] = 2; a2[smask[c]] += sblk[c];
    r = rec(a1, a2, U, F1, F2 - c2, alive1, (F2 - c2) > 0, depth + 1);
    a2[smask[c]] -= sblk[c];
    if (r != 1) { if (r == -1) assigned[c] = 0; U[smask[c]] += sblk[c]; return r; }
    assigned[c] = 0; U[smask[c]] += sblk[c];
    return 1;
}

static int cmpcls(const void *x, const void *y) {
    int a = *(const int *)x, b = *(const int *)y;
    if (sblk[a] != sblk[b]) return sblk[a] > sblk[b] ? -1 : 1;
    return a - b;
}

int main(int argc, char **argv) {
    int a = 1; k = atoi(argv[a++]);
    for (int i = 0; i < k; i++) { P[i] = atoi(argv[a++]); S[i] = atoi(argv[a++]); }
    int quiet = 0; const char *emitf = NULL;
    while (a < argc) {
        if (!strcmp(argv[a], "-maxnodes")) { maxnodes = atoll(argv[a + 1]); a += 2; }
        else if (!strcmp(argv[a], "-minmod")) { minmod = atoll(argv[a + 1]); a += 2; }
        else if (!strcmp(argv[a], "-emit")) { emitf = argv[a + 1]; a += 2; }
        else if (!strcmp(argv[a], "-quiet")) { quiet = 1; a++; }
        else { fprintf(stderr, "bad arg %s\n", argv[a]); return 1; }
    }
    if (P[0] != 3) { fprintf(stderr, "hub must be 3\n"); return 1; }
    int s0 = S[0];
    q[0] = 2 * ipow(3, s0);
    for (int i = 1; i < k; i++) q[i] = (P[i] - 1) * ipow(P[i], S[i]);
    full = (1 << k) - 1;
    int e[MAXK]; memset(e, 0, sizeof e);
    nb = ns = 0;
    while (1) {
        int sp = 0; i128 blk = 1; long long dprime = 1;
        for (int j = 1; j < k; j++) if (e[j]) { sp |= 1 << j; blk *= q[j] / ipow(P[j], e[j]); dprime *= 2; }
        if (sp && dprime >= minmod) { bmask[nb] = sp; bblk[nb] = blk; nb++; }
        for (int t = 1; t <= s0 + 1; t++) {
            if (t == 1 && !sp) continue;                       // the class mod 3 itself
            sE[ns][0] = t; for (int j = 1; j < k; j++) sE[ns][j] = e[j];
            smask[ns] = sp | (t >= 2 ? 1 : 0);
            sblk[ns] = blk * (t >= 2 ? q[0] / ipow(3, t - 1) : 1);
            if (ns >= MAXC - 1) { fprintf(stderr, "too many classes\n"); return 9; }
            ns++;
        }
        int i = 1;
        while (i < k && e[i] == S[i]) { e[i] = 0; i++; }
        if (i == k) break;
        e[i]++;
    }
    for (int c = 0; c < ns; c++) byorder[c] = c;
    qsort(byorder, ns, sizeof(int), cmpcls);
    static i128 a1[1 << MAXK], a2[1 << MAXK], U[1 << MAXK], G[1 << MAXK], al[1 << MAXK];
    for (int c = 0; c < nb; c++) {
        al[bmask[c]] += bblk[c]; computeG(al, G);
        if (G[full] <= 0) { printf("result BASE-NOT-IN-REGION\n"); return 2; }
    }
    // base tails (present in both fibres), added one index set at a time, exactly
    for (int K = 2; K <= full; K += 2) {
        i128 tot = 1, real = 1;
        for (int j = 1; j < k; j++) if (K >> j & 1) { tot *= ipow(P[j], S[j]); real *= ipow(P[j], S[j]) - 1; }
        al[K] += tot - real; computeG(al, G);
        if (G[full] <= 0) { printf("result BASE-NOT-IN-REGION (with tails)\n"); return 2; }
    }
    memcpy(a1, al, sizeof al); memcpy(a2, al, sizeof al);
    for (int c = 0; c < ns; c++) U[smask[c]] += sblk[c];
    // splittable tails
    {
        i128 p3 = ipow(3, s0);
        for (int K = 0; K <= full; K += 2) {
            i128 tot = 1, real = 1;
            for (int j = 1; j < k; j++) if (K >> j & 1) { tot *= ipow(P[j], S[j]); real *= ipow(P[j], S[j]) - 1; }
            if (K) U[K] += tot - real;                       // v_3 = 1, some exponent above its cap
            U[K | 1] += p3 * tot - (p3 - 1) * real;          // v_3 >= 2
        }
    }
    i128 F = G[full];
    double vol = 1; for (int i = 0; i < k; i++) vol *= q[i];
    if (emitf) {
        emit = fopen(emitf, "w");
        fprintf(emit, "N"); for (int i = 0; i < k; i++) fprintf(emit, " %d %d", P[i], S[i]); fprintf(emit, " limit\n");
        for (int c = 0; c < ns; c++) { fprintf(emit, "C %d", c); for (int j = 0; j < k; j++) fprintf(emit, " %d", sE[c][j]); fprintf(emit, "\n"); }
    }
    int r = rec(a1, a2, U, F, F, 1, 1, 0);
    if (emit) fclose(emit);
    if (!quiet) fprintf(stderr, "base classes %d, splittable %d, base F/vol = %.6f\n", nb, ns, (double)F / vol);
    printf("result %s  nodes %lld leaves %lld maxdepth %d\n", r == 1 ? "CERTIFIED" : (r == 0 ? "NOT-CERTIFIED" : "NODE-LIMIT"), nodes, leaves, maxdepth);
    return r == 1 ? 0 : 1;
}
