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
// usage: ./bb2 k 3 s p1 s1 ... [-minmod m] [-maxnodes n] [-emit file] [-quiet]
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
static int bmask[MAXC]; static long long bblk[MAXC];
static int sE[MAXC][MAXK];              // (t, e_1..e_{k-1}) original exponents, t = v_3(m) >= 1
static int smask[MAXC]; static long long sblk[MAXC];
static int sT[MAXC][MAXK];              // fibre exponents of the class (coordinate 0 = hub')
static int chosenT[MAXC];
static int assigned[MAXC];
static int byorder[MAXC];               // classes sorted by decreasing blocks within each mask (for branching)
static long long nodes = 0, leaves = 0, maxnodes = 4000000000LL; static int maxdepth = 0;
static FILE *emit = NULL;
static int path_c[MAXDEPTH], path_f[MAXDEPTH], path_T[MAXDEPTH];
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


static long long blkT(int c, int T) { long long b = 1; for (int j = 0; j < k; j++) if (T >> j & 1) b *= q[j] / ipow(P[j], sT[c][j]); return b; }
static long long BT[MAXC][1 << 7]; static int NT[MAXC], LT[MAXC][1 << 7];   // enlargement options per class
static void build_options(void) {
    for (int c = 0; c < ns; c++) { NT[c] = 0; int B = smask[c];
        for (int T = B; T; T = (T - 1) & B) { if (NT[c] >= 128) break; LT[c][NT[c]] = T; BT[c][NT[c]] = blkT(c, T); NT[c]++; } }
}
static i128 mincost(int c, const i128 *G, int *bestT) {
    i128 best = 0; int bt = 0;
    for (int j = 0; j < NT[c]; j++) { i128 v = (i128)BT[c][j] * G[full ^ LT[c][j]]; if (!bt || v < best) { best = v; bt = LT[c][j]; } }
    if (bestT) *bestT = bt;
    return best;
}

static void emit_leaf(int depth, const char *type, long long a, long long b) {
    (void)depth;
    if (!emit) return;
    if (type[0] == 'T') fprintf(emit, "T %lld %lld", a, b); else fprintf(emit, "%s", type);
}

static i128 Gst[2][1100][1 << MAXK];
static i128 C1[MAXC], C2[MAXC];

static int rec(i128 *a1, i128 *a2, i128 *U, i128 F1, i128 F2, int alive1, int alive2, int depth) {
    (void)U;
    nodes++;
    if (depth > maxdepth) maxdepth = depth;
    if (nodes > maxnodes || depth >= 1099) return -1;
    if (!alive1 && !alive2) return 0;
    if (!alive1 || !alive2) {
        // the surviving fibre gets every undecided class, each with its currently cheapest enlargement (exact, sequential)
        i128 al[1 << MAXK]; memcpy(al, alive1 ? a1 : a2, sizeof(i128) * (full + 1));
        i128 G[1 << MAXK];
        computeG(al, G);
        static int seqc[MAXC], seqT[MAXC]; int nseq = 0;
        for (int j = 0; j < ns; j++) { int c = byorder[j]; if (assigned[c]) continue;
            int T; i128 cst = mincost(c, G, &T);
            if (G[full] - cst <= 0) return 0;
            al[T] += blkT(c, T);
            computeG(al, G);
            seqc[nseq] = c; seqT[nseq] = T; nseq++;
        }
        leaves++;
        if (emit) { emit_leaf(depth, alive1 ? "A1" : "A2", 0, 0); fprintf(emit, " |"); for (int j = 0; j < nseq; j++) fprintf(emit, " %d:%d", seqc[j], seqT[j]); fprintf(emit, "\n"); }
        return 1;
    }
    i128 *G1 = Gst[0][depth], *G2 = Gst[1][depth];
    computeG(a1, G1); computeG(a2, G2);
    static int R[MAXC]; int nR = 0;
    for (int c = 0; c < ns; c++) if (!assigned[c]) { C1[c] = mincost(c, G1, NULL); C2[c] = mincost(c, G2, NULL); R[nR++] = c; }
    double f1 = (double)F1, f2 = (double)F2;
    double bestf = -1e300, bestth = 0.5;
    for (int g = 0; g <= 48; g++) {
        double thv = g / 48.0, sv = thv * f1 + (1 - thv) * f2;
        for (int j = 0; j < nR; j++) { int c = R[j]; double x = thv * (double)C1[c], y = (1 - thv) * (double)C2[c]; sv -= (x > y ? x : y); }
        if (sv > bestf) { bestf = sv; bestth = thv; }
    }
    // refine around the best grid point
    for (int it = 0; it < 12; it++) {
        double lo = bestth - 1.0 / (48 << it), hi = bestth + 1.0 / (48 << it);
        for (int z = 0; z < 2; z++) { double thv = z ? hi : lo; if (thv < 0 || thv > 1) continue;
            double sv = thv * f1 + (1 - thv) * f2;
            for (int j = 0; j < nR; j++) { int c = R[j]; double x = thv * (double)C1[c], y = (1 - thv) * (double)C2[c]; sv -= (x > y ? x : y); }
            if (sv > bestf) { bestf = sv; bestth = thv; } }
    }
    if (bestf > 0) {
        long long b = 1 << 16, a = (long long)llround(bestth * b);
        if (a < 0) a = 0; if (a > b) a = b;
        i128 lhs = 0, rhs = (i128)a * F1 + (i128)(b - a) * F2;
        for (int j = 0; j < nR; j++) { int c = R[j]; i128 x = (i128)a * C1[c], y = (i128)(b - a) * C2[c]; lhs += (x > y ? x : y); }
        if (lhs < rhs) { leaves++; if (emit) { emit_leaf(depth, "T", a, b); fprintf(emit, "\n"); } return 1; }
    }
    if (!nR) { leaves++; if (emit) { emit_leaf(depth, "T", 1, 2); fprintf(emit, "\n"); } return 1; }
    double th2 = f2 / (f1 + f2), bestc = -1; int c = R[0];
    for (int j = 0; j < nR; j++) { int cc = R[j]; double x = th2 * (double)C1[cc], y = (1 - th2) * (double)C2[cc]; double m = (x < y ? x : y); if (m > bestc) { bestc = m; c = cc; } }
    int T1, T2; i128 c1 = mincost(c, G1, &T1), c2 = mincost(c, G2, &T2);
    long long b1 = blkT(c, T1), b2 = blkT(c, T2);
    if (emit) fprintf(emit, "B %d %d %d\n", c, T1, T2);
    assigned[c] = 1; a1[T1] += b1;
    int r = rec(a1, a2, U, F1 - c1, F2, (F1 - c1) > 0, alive2, depth + 1);
    a1[T1] -= b1;
    if (r == 1) {
        assigned[c] = 2; a2[T2] += b2;
        r = rec(a1, a2, U, F1, F2 - c2, alive1, (F2 - c2) > 0, depth + 1);
        a2[T2] -= b2;
    }
    assigned[c] = 0;
    return r;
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
    q[0] = ipow(3, s0 - 1);
    for (int i = 1; i < k; i++) q[i] = ipow(P[i], S[i]);
    full = (1 << k) - 1;
    int e[MAXK]; memset(e, 0, sizeof e);
    nb = ns = 0;
    while (1) {
        int sp = 0; long long blk = 1, dprime = 1;
        for (int j = 1; j < k; j++) if (e[j]) { sp |= 1 << j; blk *= q[j] / ipow(P[j], e[j]); dprime *= ipow(P[j], e[j]); }
        if (sp && dprime >= minmod) { bmask[nb] = sp; bblk[nb] = blk; nb++; }
        for (int t = 1; t <= s0; t++) {
            if (t == 1 && !sp) continue;                       // the class mod 3 itself
            if (dprime * ipow(3, t) < minmod) continue;
            sE[ns][0] = t; for (int j = 1; j < k; j++) sE[ns][j] = e[j];
            sT[ns][0] = t - 1; for (int j = 1; j < k; j++) sT[ns][j] = e[j];
            smask[ns] = sp | (t >= 2 ? 1 : 0);
            sblk[ns] = blk * (t >= 2 ? q[0] / ipow(3, t - 1) : 1);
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
    memcpy(a1, al, sizeof al); memcpy(a2, al, sizeof al);
    for (int c = 0; c < ns; c++) U[smask[c]] += sblk[c];
    build_options();
    i128 F = G[full];
    double vol = 1; for (int i = 0; i < k; i++) vol *= q[i];
    if (emitf) {
        emit = fopen(emitf, "w");
        fprintf(emit, "N"); for (int i = 0; i < k; i++) fprintf(emit, " %d %d", P[i], S[i]); fprintf(emit, " minmod %lld enlarge\n", minmod);
        for (int c = 0; c < ns; c++) { fprintf(emit, "C %d", c); for (int j = 0; j < k; j++) fprintf(emit, " %d", sE[c][j]); fprintf(emit, "\n"); }
    }
    int r = rec(a1, a2, U, F, F, 1, 1, 0);
    if (emit) fclose(emit);
    if (!quiet) fprintf(stderr, "base classes %d, splittable %d, base F/vol = %.6f\n", nb, ns, (double)F / vol);
    printf("result %s  nodes %lld leaves %lld maxdepth %d\n", r == 1 ? "CERTIFIED" : (r == 0 ? "NOT-CERTIFIED" : "NODE-LIMIT"), nodes, leaves, maxdepth);
    return r == 1 ? 0 : 1;
}
