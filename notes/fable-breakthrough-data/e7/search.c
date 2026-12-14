// search.c -- coordinate descent over per-divisor kept sets T(d) for Theorem B / B+ (guide only; exact check in bplus.py)
// usage: ./search k p1 s1 ... pk sk  th1 ... thk  [-m3 m1 m2 ... ms (explicit weights for prime 1)] [-init file] [-out file] [-seed n] [-anneal iters T0]
// objective: min over lambda in [0,1] of Z(lambda) (grid), -inf if some y_i <= 0
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#define MAXK 9
#define MAXD 20000
#define MAXS 12

static int k, P[MAXK], S[MAXK];
static double TH[MAXK];
static int nd;
static int E[MAXD][MAXK];
static int SUP[MAXD], T[MAXD];
static double MULT[MAXD];
static double pw[MAXK][MAXS + 1];
static int have_m1 = 0;           // explicit weight vector for prime index 0 (valid only when its slab counts are all 1)
static double M1[MAXS + 1];
static double mw[MAXK][MAXS + 1]; // current weights m_i(t)
static double yv[MAXK];
static double u[1 << MAXK];
static double Zc[1 << MAXK][MAXK / 2 + 2];
static int deg;

static int compute_weights(void) {
    static double n[MAXK][MAXS + 1];
    for (int i = 0; i < k; i++) for (int t = 0; t <= S[i]; t++) n[i][t] = 0;
    for (int d = 0; d < nd; d++) {
        int t = T[d];
        if ((t & (t - 1)) == 0) { int i = __builtin_ctz(t); n[i][E[d][i]] += MULT[d]; }
    }
    for (int i = 0; i < k; i++) {
        double y = pw[i][S[i]];
        for (int t = 1; t <= S[i]; t++) y -= n[i][t] * pw[i][S[i] - t];
        if (y <= 0.5) return 0;
        yv[i] = y;
        double acc = 1.0;
        int allone = 1;
        for (int t = 1; t <= S[i]; t++) if (n[i][t] != 1) allone = 0;
        (void)allone;
        for (int t = 1; t <= S[i]; t++) {
            double D = 0;
            for (int l = t + 1; l <= S[i]; l++) D += n[i][l] / pw[i][l - t];
            int c = P[i] - (int)ceil(n[i][t] - 1e-12) - (int)floor(D + 1e-12);
            if (c < 1) c = 1;
            acc /= c;
            double mU = pw[i][S[i] - t] / y;
            mw[i][t] = (1 - TH[i]) * mU + TH[i] * acc;
            if (i == 0 && have_m1) { if (!allone) return 0; mw[i][t] = M1[t]; }
        }
    }
    return 1;
}

static double eval(void) {
    if (!compute_weights()) return -1e9;
    int full = (1 << k);
    for (int I = 0; I < full; I++) u[I] = 0;
    for (int d = 0; d < nd; d++) {
        int t = T[d];
        if ((t & (t - 1)) == 0) continue;
        double w = 1;
        for (int i = 0; i < k; i++) if (t >> i & 1) w *= mw[i][E[d][i]];
        u[t] += MULT[d] * w;
    }
    deg = k / 2;
    for (int Sx = 0; Sx < full; Sx++) {
        for (int j = 0; j <= deg; j++) Zc[Sx][j] = 0;
        if (__builtin_popcount(Sx) < 2) { Zc[Sx][0] = 1; continue; }
        int lo = Sx & -Sx, rest = Sx ^ lo;
        for (int j = 0; j <= deg; j++) Zc[Sx][j] = Zc[rest][j];
        for (int J = rest; J; J = (J - 1) & rest) {
            int K = J | lo;
            double uk = u[K];
            if (uk == 0) continue;
            double *sub = Zc[Sx ^ K];
            for (int j = 0; j < deg; j++) Zc[Sx][j + 1] -= uk * sub[j];
        }
    }
    double *c = Zc[full - 1];
    double mn = 1e9;
    for (int g = 0; g <= 400; g++) {
        double lam = g / 400.0, v = 0;
        for (int j = deg; j >= 0; j--) v = v * lam + c[j];
        if (v < mn) mn = v;
    }
    return mn;
}

static unsigned long long rs = 88172645463325252ULL;
static double rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (rs >> 11) * (1.0 / 9007199254740992.0); }

int main(int argc, char **argv) {
    int a = 1;
    k = atoi(argv[a++]);
    for (int i = 0; i < k; i++) { P[i] = atoi(argv[a++]); S[i] = atoi(argv[a++]); }
    for (int i = 0; i < k; i++) TH[i] = atof(argv[a++]);
    const char *init = NULL, *out = NULL, *multf = NULL;
    long aniters = 0; double T0 = 0; int noslab0 = 0, noopt = 0;
    while (a < argc) {
        if (!strcmp(argv[a], "-init")) { init = argv[a + 1]; a += 2; }
        else if (!strcmp(argv[a], "-out")) { out = argv[a + 1]; a += 2; }
        else if (!strcmp(argv[a], "-mult")) { multf = argv[a + 1]; a += 2; }
        else if (!strcmp(argv[a], "-seed")) { rs ^= strtoull(argv[a + 1], 0, 10) * 0x9E3779B97F4A7C15ULL; a += 2; }
        else if (!strcmp(argv[a], "-anneal")) { aniters = atol(argv[a + 1]); T0 = atof(argv[a + 2]); a += 3; }
        else if (!strcmp(argv[a], "-m1")) { have_m1 = 1; for (int t = 1; t <= S[0]; t++) M1[t] = atof(argv[a + t]); a += 1 + S[0]; }
        else if (!strcmp(argv[a], "-noslab0")) { noslab0 = 1; a += 1; }
        else if (!strcmp(argv[a], "-noopt")) { noopt = 1; a += 1; }
        else { fprintf(stderr, "bad arg %s\n", argv[a]); return 1; }
    }
    for (int i = 0; i < k; i++) { pw[i][0] = 1; for (int t = 1; t <= S[i]; t++) pw[i][t] = pw[i][t - 1] * P[i]; }
    // enumerate divisors
    int e[MAXK]; memset(e, 0, sizeof e); nd = 0;
    while (1) {
        int i = 0;
        while (i < k && e[i] == S[i]) { e[i] = 0; i++; }
        if (i == k) break;
        e[i]++;
        int sp = 0;
        for (int j = 0; j < k; j++) { E[nd][j] = e[j]; if (e[j]) sp |= 1 << j; }
        SUP[nd] = sp; T[nd] = sp; MULT[nd] = 1; nd++;
    }
    if (init) {
        FILE *f = fopen(init, "r"); char line[512];
        while (f && fgets(line, sizeof line, f)) {
            if (line[0] != 'D') continue;
            int ee[MAXK], t; char *q = line + 1;
            for (int j = 0; j < k; j++) ee[j] = (int)strtol(q, &q, 10);
            while (*q == ' ') q++;
            q++; t = (int)strtol(q, &q, 10);
            for (int d = 0; d < nd; d++) { int ok = 1; for (int j = 0; j < k; j++) if (E[d][j] != ee[j]) ok = 0; if (ok) { T[d] = t; break; } }
        }
        if (f) fclose(f);
    }
    if (multf) {
        FILE *f = fopen(multf, "r"); char line[512];
        while (f && fgets(line, sizeof line, f)) {
            if (line[0] != 'M') continue;
            int ee[MAXK]; char *q = line + 1;
            for (int j = 0; j < k; j++) ee[j] = (int)strtol(q, &q, 10);
            double c = strtod(q, &q);
            for (int d = 0; d < nd; d++) { int ok = 1; for (int j = 0; j < k; j++) if (E[d][j] != ee[j]) ok = 0; if (ok) { MULT[d] = c; break; } }
        }
        if (f) fclose(f);
    }
    double cur = eval();
    fprintf(stderr, "start %.9f  (nd=%d)\n", cur, nd);
    for (int sweep = 0; sweep < (noopt ? 0 : 60); sweep++) {
        int changed = 0;
        for (int d = 0; d < nd; d++) {
            int sp = SUP[d], best = T[d]; double bv = cur;
            for (int t = sp; t; t = (t - 1) & sp) {
                if (t == T[d]) continue;
                if (noslab0 && t == 1 && sp != 1) continue;   // never drop onto a pure power of prime 0
                int old = T[d]; T[d] = t; double v = eval(); T[d] = old;
                if (v > bv + 1e-13) { bv = v; best = t; }
            }
            if (best != T[d]) { T[d] = best; cur = bv; changed++; }
        }
        fprintf(stderr, "sweep %d: %.9f (%d changes)\n", sweep, cur, changed);
        if (!changed) break;
    }
    if (aniters > 0) {
        static int bestT[MAXD]; double bestv = cur; memcpy(bestT, T, sizeof(int) * nd);
        for (long it = 0; it < aniters; it++) {
            double temp = T0 * (1.0 - (double)it / aniters);
            int d = (int)(rnd() * nd); int sp = SUP[d];
            if ((sp & (sp - 1)) == 0) continue;
            int t; do { t = ((int)(rnd() * (1 << k))) & sp; } while (t == 0 || t == T[d] || (noslab0 && t == 1));
            int old = T[d]; T[d] = t; double v = eval();
            if (v >= cur || rnd() < exp((v - cur) / (temp + 1e-12))) { cur = v; if (v > bestv) { bestv = v; memcpy(bestT, T, sizeof(int) * nd); } }
            else T[d] = old;
        }
        memcpy(T, bestT, sizeof(int) * nd); cur = eval();
        fprintf(stderr, "after anneal: %.9f\n", cur);
        for (int sweep = 0; sweep < 30; sweep++) {
            int changed = 0;
            for (int d = 0; d < nd; d++) {
                int sp = SUP[d], best = T[d]; double bv = cur;
                for (int t = sp; t; t = (t - 1) & sp) {
                    if (t == T[d]) continue;
                    if (noslab0 && t == 1 && sp != 1) continue;
                    int old = T[d]; T[d] = t; double v = eval(); T[d] = old;
                    if (v > bv + 1e-13) { bv = v; best = t; }
                }
                if (best != T[d]) { T[d] = best; cur = bv; changed++; }
            }
            if (!changed) break;
        }
        fprintf(stderr, "final: %.9f\n", cur);
    }
    printf("%.9f\n", cur);
    if (out) {
        FILE *f = fopen(out, "w");
        fprintf(f, "Z1 %.9f\n", cur);
        for (int d = 0; d < nd; d++) if (T[d] != SUP[d]) {
            fprintf(f, "D");
            for (int j = 0; j < k; j++) fprintf(f, " %d", E[d][j]);
            fprintf(f, " T %d\n", T[d]);
        }
        fclose(f);
    }
    return 0;
}
