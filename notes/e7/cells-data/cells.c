// cells.c -- Theorem D_Q search (cells x mod Q), exact __int128 arithmetic; writes certificates for checkQ.py.
//
// N = prod p_i^{S_i}, Q = prod p_i^{R_i} | N, Q <= 64.  Cells = residues c mod Q; cell c is Z/(N/Q) via x = c + Q x'.
// Fibre coordinates: the i with S_i > R_i, q_i = p_i^{S_i - R_i}.  A class a (mod m), m = prod p_i^{e_i}, g = gcd(m,Q),
// lies in the cells c = a (mod g); inside each it is a class with index set B = {i : e_i > R_i} and
// blocks = prod_{i in B} q_i / p_i^{e_i - R_i}.  B empty (m | Q): the class fills its cells (kills them).
// WLOG every divisor m >= minmod of N is used, and for every prime p | Q the class mod p is 0 (mod p).
// Node: alive cells A (not killed, load in the Shearer region SR), undecided classes.
// Leaf (T_Q): integers theta_v >= 0 (v in A) with
//      sum_{undecided tau} max_rho sum_{v in A, v = rho mod g_tau} theta_v cost_v(tau)  <  sum_{v in A} theta_v F_v,
//   cost_v(tau) = blocks(tau) G_v[V \ B_tau]   (plain)   or   min_{0 != T subset B} blocks_T(tau) G_v[V \ T]  (-enl),
//   cost_v(tau) = F_v if B_tau is empty.
// Otherwise branch on a class tau: one child per distinct nonempty set (cells(rho) & A), rho = 0..g-1 ascending,
// first occurrence; if all are empty, a single child.  With -enl an assigned class is put into cell v enlarged to the
// T minimising blocks_T G_v[V\T] (ties: first T in the order T = B, (T-1)&B, ...).
// Certificate (preorder): "B m" or "T v:theta ..." lines.  Header: N Q minmod enl.
//
// usage: ./cells N Q [-minmod m] [-enl] [-maxnodes n] [-tlimit s] [-emit file] [-quiet]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>

typedef __int128 i128;
#define MAXP 12
#define MAXK 10
#define MAXCL 20000
#define MAXG 40000
#define MAXCELL 64
#define MAXDEPTH 20000

static long long N, Q, minmod = 2;
static int np, P[MAXP], S[MAXP], R[MAXP];
static int k, cidx[MAXK]; static long long q[MAXK]; static int full;
static int enl = 0, quiet = 0, sym = 0; static int ngrp, grpu[4096], grpt[4096];
static long long maxnodes = 2000000000LL; static double tlimit = 1e18;
static FILE *emit = NULL;

// classes
static int ncl; static long long cm[MAXCL]; static int cB[MAXCL], cg[MAXCL], cT[MAXCL][MAXK], cgrp[MAXCL];
static long long cblk[MAXCL];
static int assigned[MAXCL];
// divisors of Q (gcd values)
static int ngd; static long long gdv[64]; static unsigned long long gmask[64][MAXCELL]; // gmask[gi][rho]
static int gdIndex(long long g) { for (int i = 0; i < ngd; i++) if (gdv[i] == g) return i; return -1; }
// groups: (shape, gi).  plain: shape = B, weight = blocks; enl: shape = (B, t-vector), weight = count
static int ngr; static int grB[MAXG], grgi[MAXG], grrep[MAXG]; static i128 grw[MAXG];
static int grcls_start[MAXG], grcls_n[MAXG]; static int grcls[MAXCL];

static int nc; // = Q
static i128 *G[MAXCELL];      // G[v][S]
static unsigned long long alive;

static long long ipow(long long b, int e) { long long r = 1; while (e-- > 0) r *= b; return r; }
static long double done_frac = 0; static long long nodes = 0, leaves = 0; static int maxdepth = 0; static clock_t t0;

static void computeG_from(const i128 *alpha, i128 *Gv) {
    Gv[0] = 1;
    for (int Sx = 1; Sx <= full; Sx++) {
        int lo = Sx & -Sx, i = __builtin_ctz(lo), rest = Sx ^ lo;
        i128 v = ((i128)q[i] - alpha[lo]) * Gv[rest];
        for (int J = rest; J; J = (J - 1) & rest) { i128 al = alpha[J | lo]; if (al) v -= al * Gv[Sx ^ (J | lo)]; }
        Gv[Sx] = v;
    }
}
// (A1): add x blocks on index set B:  G[Sx] -= x G[Sx \ B] for all Sx containing B (G[Sx\B] does not change)
static void addload(i128 *Gv, int B, i128 x) {
    int comp = full ^ B;
    // iterate Sx = B | J, J subset of comp; descending J so that G[J] (J has no B bits) is unchanged anyway
    for (int J = comp;; J = (J - 1) & comp) { Gv[B | J] -= x * Gv[J]; if (!J) break; }
}
static long long blkT(int c, int T) { long long b = 1; for (int j = 0; j < k; j++) if (T >> j & 1) b *= q[j] / ipow(P[cidx[j]], cT[c][j]); return b; }
static i128 cost(int c, int v, int *bestT) {
    int B = cB[c];
    if (!B) { if (bestT) *bestT = 0; return G[v][full]; }
    if (!enl) { if (bestT) *bestT = B; return (i128)cblk[c] * G[v][full ^ B]; }
    i128 best = 0; int bt = 0;
    for (int T = B; T; T = (T - 1) & B) { i128 val = (i128)blkT(c, T) * G[v][full ^ T]; if (!bt || val < best) { best = val; bt = T; } }
    if (bestT) *bestT = bt;
    return best;
}

// assignment of class c with residue rho; returns mask of cells touched (alive before); Tused per cell
static int Tstack[MAXDEPTH][MAXCELL];
static unsigned long long apply(int c, int rho, int depth, unsigned long long *touched) {
    unsigned long long cells = gmask[cg[c]][rho] & alive, before = alive;
    *touched = cells;
    for (int v = 0; v < nc; v++) if (cells >> v & 1) {
        if (!cB[c]) { alive &= ~(1ULL << v); continue; }
        int T; i128 x;
        if (enl) { cost(c, v, &T); x = blkT(c, T); } else { T = cB[c]; x = cblk[c]; }
        Tstack[depth][v] = T;
        addload(G[v], T, x);
        if (G[v][full] <= 0) alive &= ~(1ULL << v);
    }
    return before;
}
static void revert(int c, int depth, unsigned long long touched, unsigned long long before) {
    for (int v = 0; v < nc; v++) if (touched >> v & 1) {
        if (!cB[c]) continue;
        int T = Tstack[depth][v]; i128 x = enl ? blkT(c, T) : cblk[c];
        addload(G[v], T, -x);
    }
    alive = before;
}

// ---- float optimisation of lambda over alive cells ----
static double lam[MAXDEPTH > 0 ? 1 : 1][MAXCELL];
static double *U;   // U[g*nc + v] = unit cost / F_v  (float)
static double gw[MAXG]; static int gact[MAXG], nact;

static double phi(const double *l, double *grad) {
    double tot = 0;
    if (grad) for (int v = 0; v < nc; v++) grad[v] = 0;
    for (int a = 0; a < nact; a++) {
        int g = gact[a], gi = grgi[g]; double best = -1; int br = -1;
        const double *u = U + (size_t)g * nc;
        for (int rho = 0; rho < gdv[gi]; rho++) {
            unsigned long long m = gmask[gi][rho] & alive; if (!m) continue;
            double s = 0; for (unsigned long long t = m; t; t &= t - 1) { int v = __builtin_ctzll(t); s += l[v] * u[v]; }
            if (s > best) { best = s; br = rho; }
        }
        if (br < 0) continue;
        tot += gw[g] * best;
        if (grad) for (unsigned long long t = gmask[gi][br] & alive; t; t &= t - 1) { int v = __builtin_ctzll(t); grad[v] += gw[g] * u[v]; }
    }
    return tot;
}

static i128 cachedCost[MAXG][MAXCELL]; // exact unit cost per group per cell (for current node)

static void emit_line(const char *s) { if (emit) fputs(s, emit); }

static int path_c[MAXDEPTH], path_r[MAXDEPTH];
static double gF[MAXCELL]; static int rootdepth;

static int rec(int depth, double *lparent, long double w) {
    nodes++;
    if (depth > maxdepth) maxdepth = depth;
    if (nodes > maxnodes || (double)(clock() - t0) / CLOCKS_PER_SEC > tlimit) return -1;
    if (!quiet && (nodes & ((1 << 16) - 1)) == 0) { fprintf(stderr, "  nodes %lld leaves %lld done %.3Le%% t %.0fs\n", nodes, leaves, 100 * done_frac, (double)(clock() - t0) / CLOCKS_PER_SEC); }
    if (!alive) {
        // explicit assignment refuting the hypothesis (for this enlargement rule)
        printf("NOT-CERTIFIED at depth %d: assignment (m:rho)", depth);
        for (int d = 0; d < depth; d++) printf(" %lld:%d", cm[path_c[d]], path_r[d]);
        printf("\n");
        return 0;
    }
    // active groups and exact/float unit costs
    nact = 0;
    for (int g = 0; g < ngr; g++) {
        if (grw[g] <= 0) continue;
        gact[nact++] = g; gw[g] = (double)grw[g];
        int c = grrep[g];
        for (unsigned long long t = alive; t; t &= t - 1) {
            int v = __builtin_ctzll(t);
            i128 cc;
            if (enl || !cB[c]) cc = cost(c, v, NULL); else cc = G[v][full ^ cB[c]];
            cachedCost[g][v] = cc;
            U[(size_t)g * nc + v] = (double)cc / gF[v];
        }
    }
    for (unsigned long long t = alive; t; t &= t - 1) { int v = __builtin_ctzll(t); gF[v] = (double)G[v][full]; }
    for (int a = 0; a < nact; a++) { int g = gact[a]; for (unsigned long long t = alive; t; t &= t - 1) { int v = __builtin_ctzll(t); U[(size_t)g * nc + v] = (double)cachedCost[g][v] / gF[v]; } }
    // lambda: warm start
    double l[MAXCELL], best[MAXCELL], grad[MAXCELL]; int na = 0; double s = 0;
    for (int v = 0; v < nc; v++) { l[v] = (alive >> v & 1) ? (lparent[v] > 1e-12 ? lparent[v] : 1e-3) : 0; s += l[v]; na += (alive >> v & 1); }
    for (int v = 0; v < nc; v++) l[v] /= s;
    double bestphi = 1e300; memcpy(best, l, sizeof(l));
    // rule (A): a single cell that stays in SR even with every undecided class added (none of them can kill it)
    if (na <= 2 && nact > 0) {
        for (unsigned long long t = alive; t; t &= t - 1) {
            int v = __builtin_ctzll(t), okA = 1, nadd = 0;
            static int addB[MAXCL]; static i128 addx[MAXCL];
            for (int c = 0; c < ncl && okA; c++) if (!assigned[c]) {
                if (!cB[c]) { okA = 0; break; }
                addB[nadd] = cB[c]; addx[nadd] = cblk[c]; addload(G[v], cB[c], cblk[c]); nadd++;
                if (G[v][full] <= 0) okA = 0;
            }
            for (int j = nadd - 1; j >= 0; j--) addload(G[v], addB[j], -addx[j]);
            if (okA) { leaves++; done_frac += w; if (emit) fprintf(emit, "A %d\n", v); return 1; }
        }
    }
    if (nact == 0) bestphi = 0;
    else if (na == 2) {
        int v1 = __builtin_ctzll(alive), v2 = __builtin_ctzll(alive & (alive - 1));
        double lo = 0, hi = 1;
        for (int it = 0; it < 60; it++) {
            double m1 = lo + (hi - lo) / 3, m2 = hi - (hi - lo) / 3;
            l[v1] = m1; l[v2] = 1 - m1; double f1 = phi(l, NULL);
            l[v1] = m2; l[v2] = 1 - m2; double f2 = phi(l, NULL);
            if (f1 < f2) hi = m2; else lo = m1;
        }
        l[v1] = (lo + hi) / 2; l[v2] = 1 - l[v1]; bestphi = phi(l, NULL); memcpy(best, l, sizeof(l));
    }
    else {
        for (int it = 0; it < 300; it++) {
            if (it == 150 && bestphi >= 1.0) { for (int v = 0; v < nc; v++) l[v] = (alive >> v & 1) ? 1.0 / na : 0; }
            double f = phi(l, grad);
            if (f < bestphi) { bestphi = f; memcpy(best, l, sizeof(l)); }
            if (na == 1) break;
            double mx = 0, mean = 0; for (int v = 0; v < nc; v++) if (alive >> v & 1) mean += l[v] * grad[v];
            for (int v = 0; v < nc; v++) if (alive >> v & 1) { double d = fabs(grad[v] - mean); if (d > mx) mx = d; }
            if (mx <= 0) break;
            double eta = 2.0 / (mx * sqrt(1.0 + (it % 150)));
            double z = 0; for (int v = 0; v < nc; v++) if (alive >> v & 1) { l[v] *= exp(-eta * (grad[v] - mean)); if (l[v] < 1e-30) l[v] = 1e-30; z += l[v]; }
            for (int v = 0; v < nc; v++) l[v] /= z;
        }
    }
    if (depth == rootdepth && !quiet) fprintf(stderr, "  root: alive cells %d, min Phi (float) = %.6f\n", na, bestphi);
    // exact check
    if (bestphi < 1.0) {
        i128 th[MAXCELL]; i128 rhs = 0; int ok = 1;
        for (int v = 0; v < nc; v++) { th[v] = 0; if (alive >> v & 1) { long double x = ldexpl((long double)best[v], 80) / (long double)G[v][full]; th[v] = (i128)x; rhs += th[v] * G[v][full]; } }
        i128 lhs = 0, LIM = ((i128)1) << 120;
        for (int a = 0; a < nact && ok; a++) {
            int g = gact[a], gi = grgi[g]; i128 mx = 0;
            for (int rho = 0; rho < gdv[gi]; rho++) {
                unsigned long long m = gmask[gi][rho] & alive; if (!m) continue;
                i128 sm = 0; for (unsigned long long t = m; t; t &= t - 1) { int v = __builtin_ctzll(t); sm += th[v] * cachedCost[g][v]; }
                if (sm > mx) mx = sm;
            }
            if (mx > 0 && mx > LIM / grw[g]) { ok = 0; break; }
            lhs += grw[g] * mx;
            if (lhs > LIM) { ok = 0; break; }
        }
        if (ok && lhs < rhs) {
            leaves++; done_frac += w;
            if (emit) {
                fprintf(emit, "T");
                for (int v = 0; v < nc; v++) if (alive >> v & 1) {
                    unsigned long long hi = (unsigned long long)(th[v] >> 64), lo = (unsigned long long)th[v];
                    if (hi) fprintf(emit, " %d:%llu*2^64+%llu", v, hi, lo); else fprintf(emit, " %d:%llu", v, lo);
                }
                fprintf(emit, "\n");
            }
            return 1;
        }
    }
    // branch: group with largest second-best value
    double bv = -1; int bg = -1;
    for (int a = 0; a < nact; a++) {
        int g = gact[a], gi = grgi[g]; double m1 = -1, m2 = -1;
        const double *u = U + (size_t)g * nc;
        for (int rho = 0; rho < gdv[gi]; rho++) {
            unsigned long long m = gmask[gi][rho] & alive; if (!m) continue;
            double sm = 0; for (unsigned long long t = m; t; t &= t - 1) { int v = __builtin_ctzll(t); sm += best[v] * u[v]; }
            if (sm > m1) { m2 = m1; m1 = sm; } else if (sm > m2) m2 = sm;
        }
        int c = -1; for (int j = 0; j < grcls_n[g]; j++) { int cc = grcls[grcls_start[g] + j]; if (!assigned[cc]) { c = cc; break; } }
        if (c < 0) continue;
        double val = (enl ? 1.0 : (double)cblk[c]) * (m2 > 0 ? m2 : 0) + 1e-300 * (double)cblk[c];
        if (val > bv) { bv = val; bg = g; }
    }
    if (bg < 0) { // nothing undecided and alive nonempty: leaf with any theta (cannot happen: phi = 0 < 1 above)
        leaves++; done_frac += w; if (emit) fprintf(emit, "T %d:1\n", __builtin_ctzll(alive)); return 1;
    }
    int c = -1; for (int j = 0; j < grcls_n[bg]; j++) { int cc = grcls[grcls_start[bg] + j]; if (!assigned[cc]) { c = cc; break; } }
    if (emit) fprintf(emit, "B %lld\n", cm[c]);
    assigned[c] = 1; grw[cgrp[c]] -= enl ? 1 : cblk[c];
    int gi = cg[c]; unsigned long long seen[MAXCELL]; int nseen = 0, res = 1;
    path_c[depth] = c;
    // candidate residues: orbit representatives under the stabiliser of the path (if -sym)
    int isrep[MAXCELL]; long long gv = gdv[gi];
    for (int rho = 0; rho < gv; rho++) isrep[rho] = 1;
    if (sym) {
        static int stu[4096], stt[4096]; int ns = 0;
        for (int a = 0; a < ngrp; a++) {
            int u = grpu[a], t = grpt[a], okh = 1;
            for (int d = 0; d < depth && okh; d++) { if (path_r[d] < 0) continue; long long g2 = gdv[cg[path_c[d]]]; if (((long long)u * path_r[d] + t) % g2 != path_r[d] % g2) okh = 0; }
            if (okh) { stu[ns] = u; stt[ns] = t; ns++; }
        }
        for (int rho = 0; rho < gv; rho++) if (isrep[rho]) for (int a = 0; a < ns; a++) { int im = (int)(((long long)stu[a] * rho + stt[a]) % gv); if (im > rho) isrep[im] = 0; }
    }
    int nch = 0; { unsigned long long sn[MAXCELL]; int nn = 0;
      for (int rho = 0; rho < gv; rho++) { if (!isrep[rho]) continue; unsigned long long m = gmask[gi][rho] & alive; if (!m) continue; int dup = 0; for (int j = 0; j < nn; j++) if (sn[j] == m) dup = 1; if (!dup) sn[nn++] = m; } nch = nn; }
    for (int rho = 0; rho < gv && res == 1; rho++) {
        if (!isrep[rho]) continue;
        unsigned long long m = gmask[gi][rho] & alive; if (!m) continue;
        int dup = 0; for (int j = 0; j < nseen; j++) if (seen[j] == m) dup = 1;
        if (dup) continue;
        seen[nseen++] = m;
        unsigned long long touched, before = apply(c, rho, depth, &touched);
        path_r[depth] = rho;
        res = rec(depth + 1, best, w / nch);
        revert(c, depth, touched, before);
    }
    if (nseen == 0) { path_r[depth] = -1; res = rec(depth + 1, best, w); }
    assigned[c] = 0; grw[cgrp[c]] += enl ? 1 : cblk[c];
    return res;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: cells N Q [-minmod m] [-enl] [-maxnodes n] [-tlimit s] [-emit f] [-quiet]\n"); return 1; }
    N = atoll(argv[1]); Q = atoll(argv[2]);
    const char *emitf = NULL;
    for (int i = 3; i < argc; i++) {
        if (!strcmp(argv[i], "-minmod")) minmod = atoll(argv[++i]);
        else if (!strcmp(argv[i], "-enl")) enl = 1;
        else if (!strcmp(argv[i], "-sym")) sym = 1;
        else if (!strcmp(argv[i], "-maxnodes")) maxnodes = atoll(argv[++i]);
        else if (!strcmp(argv[i], "-tlimit")) tlimit = atof(argv[++i]);
        else if (!strcmp(argv[i], "-emit")) emitf = argv[++i];
        else if (!strcmp(argv[i], "-quiet")) quiet = 1;
    }
    if (N % Q || Q > MAXCELL || Q < 2) { fprintf(stderr, "need Q | N, 2 <= Q <= 64\n"); return 1; }
    { long long n = N; np = 0; for (long long d = 2; d * d <= n; d++) if (n % d == 0) { P[np] = d; S[np] = 0; while (n % d == 0) { n /= d; S[np]++; } np++; } if (n > 1) { P[np] = n; S[np] = 1; np++; } }
    k = 0;
    for (int i = 0; i < np; i++) { R[i] = 0; long long t = Q; while (t % P[i] == 0) { t /= P[i]; R[i]++; } if (S[i] > R[i]) { cidx[k] = i; q[k] = ipow(P[i], S[i] - R[i]); k++; } }
    full = (1 << k) - 1; nc = (int)Q;
    ngd = 0; for (long long d = 1; d <= Q; d++) if (Q % d == 0) { gdv[ngd] = d; for (int rho = 0; rho < d; rho++) { unsigned long long m = 0; for (int c = 0; c < nc; c++) if (c % d == rho) m |= 1ULL << c; gmask[ngd][rho] = m; } ngd++; }
    // classes
    int e[MAXP]; memset(e, 0, sizeof e);
    i128 *alpha0 = calloc(full + 1, sizeof(i128));
    ncl = 0; int nbase = 0;
    i128 *Gb = calloc(full + 1, sizeof(i128));
    computeG_from(alpha0, Gb);
    int basefail = 0;
    for (;;) {
        long long m = 1, g = 1; int B = 0; long long blk = 1; int T[MAXK];
        for (int i = 0; i < np; i++) { m *= ipow(P[i], e[i]); g *= ipow(P[i], e[i] < R[i] ? e[i] : R[i]); }
        for (int j = 0; j < k; j++) { int i = cidx[j]; T[j] = 0; if (e[i] > R[i]) { B |= 1 << j; T[j] = e[i] - R[i]; blk *= q[j] / ipow(P[i], T[j]); } }
        if (m >= minmod && m > 1) {
            if (g == 1) { addload(Gb, B, blk); nbase++; if (Gb[full] <= 0) basefail = 1; }
            else { cm[ncl] = m; cB[ncl] = B; cblk[ncl] = blk; cg[ncl] = gdIndex(g); memcpy(cT[ncl], T, sizeof T); ncl++; }
        }
        int i = 0; while (i < np && e[i] == S[i]) { e[i] = 0; i++; } if (i == np) break; e[i]++;
    }
    if (basefail) { printf("N %lld Q %lld: base load already outside SR -> NOT-CERTIFIED (base)\n", N, Q); return 2; }
    for (int v = 0; v < nc; v++) { G[v] = malloc((full + 1) * sizeof(i128)); memcpy(G[v], Gb, (full + 1) * sizeof(i128)); }
    alive = (nc == 64) ? ~0ULL : ((1ULL << nc) - 1);
    // groups
    ngr = 0;
    int *order = malloc(ncl * sizeof(int)); for (int c = 0; c < ncl; c++) order[c] = c;
    // sort classes by decreasing blocks (stable by modulus)
    for (int a = 1; a < ncl; a++) { int x = order[a], b = a - 1; while (b >= 0 && (cblk[order[b]] < cblk[x] || (cblk[order[b]] == cblk[x] && cm[order[b]] > cm[x]))) { order[b + 1] = order[b]; b--; } order[b + 1] = x; }
    for (int a = 0; a < ncl; a++) {
        int c = order[a], g = -1;
        for (int h = 0; h < ngr; h++) { int r = grrep[h]; if (grB[h] == cB[c] && grgi[h] == cg[c] && (!enl || !memcmp(cT[r], cT[c], sizeof(int) * k))) { g = h; break; } }
        if (g < 0) { g = ngr++; grB[g] = cB[c]; grgi[g] = cg[c]; grrep[g] = c; grw[g] = 0; grcls_n[g] = 0; }
        cgrp[c] = g; grw[g] += enl ? 1 : cblk[c]; grcls_n[g]++;
    }
    { int pos = 0; for (int g = 0; g < ngr; g++) { grcls_start[g] = pos; pos += grcls_n[g]; grcls_n[g] = 0; }
      for (int a = 0; a < ncl; a++) { int c = order[a], g = cgrp[c]; grcls[grcls_start[g] + grcls_n[g]++] = c; } }
    U = malloc((size_t)ngr * nc * sizeof(double));
    if (emitf) { emit = fopen(emitf, "w"); fprintf(emit, "N %lld Q %lld minmod %lld enl %d sym %d\n", N, Q, minmod, enl, sym); }
    // fix the classes mod p (p | Q prime) at residue 0
    int depth0 = 0;
    for (int c = 0; c < ncl; c++) {
        int isprime = 0; for (int i = 0; i < np; i++) if (cm[c] == P[i] && R[i] >= 1) isprime = 1;
        if (isprime && !cB[c]) { unsigned long long touched; apply(c, 0, depth0, &touched); assigned[c] = 1; grw[cgrp[c]] -= enl ? 1 : cblk[c]; path_c[depth0] = c; path_r[depth0] = 0; depth0++; }
    }
    t0 = clock();
    double l0[MAXCELL]; for (int v = 0; v < nc; v++) l0[v] = 1.0 / nc;
    if (!quiet) printf("N %lld Q %lld k %d cells %d classes %d (base %d) groups %d enl %d\n", N, Q, k, nc, ncl, nbase, ngr, enl);
    if (sym) { ngrp = 0; long long rad = 1; for (int i = 0; i < np; i++) if (R[i]) rad *= P[i];
        for (int u = 1; u < Q; u++) { long long a = u, b = Q; while (b) { long long t2 = a % b; a = b; b = t2; } if (a != 1) continue;
            for (long long t = 0; t < Q; t += rad) { grpu[ngrp] = u; grpt[ngrp] = (int)t; ngrp++; } } }
    rootdepth = depth0;
    int r = rec(depth0, l0, 1.0L);
    double el = (double)(clock() - t0) / CLOCKS_PER_SEC;
    printf("N %lld Q %lld enl %d sym %d: %s nodes %lld leaves %lld depth %d time %.1fs done %.4Lf%%\n", N, Q, enl, sym,
           r == 1 ? "CERTIFIED" : r == 0 ? "REFUTED-HYPOTHESIS" : "LIMIT", nodes, leaves, maxdepth, el, 100 * done_frac);
    if (emit) fclose(emit);
    return r == 1 ? 0 : (r == 0 ? 3 : 4);
}
