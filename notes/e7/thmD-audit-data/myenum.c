// Own candidate enumerator (Brief 146): every odd n in [lo, hi) with sigma(n) >= 2n and psi(n) >= 1 - 1e-9,
// psi(n) = prod(1+x_i) - sum x_i - 1, x_i = (p^s - 1)/((p-2) p^s + 1). DFS over factorisations in increasing primes.
// Prune (sound overbounds): an existing prime's x_i <= 1/(p_i-2) and abundancy factor <= p_i/(p_i-1) whatever its
// final exponent; new primes q > last add factors <= q/(q-1) and x <= 1/(q-2), and the smallest available new
// primes whose product fits into hi/n give the largest bound (both quantities increase with every x / factor).
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long double ld;
static long long hi, lo;
static int P[1000000], np; static long long warn;
static int ps[40], es[40], d;
static long long cnt;
static ld psi_of(ld *x, int m) { ld pr = 1, s = 0; for (int i = 0; i < m; i++) { pr *= 1 + x[i]; s += x[i]; } return pr - s - 1; }
static void dfs(int pi, long long n, ld ab, ld abmax) {
    // current: n = prod ps^es (d primes). evaluate n itself
    ld x[40], xm[40];
    for (int i = 0; i < d; i++) {
        ld pp = powl(ps[i], es[i]);
        x[i] = (pp - 1) / ((ps[i] - 2) * pp + 1);
        xm[i] = 1.0L / (ps[i] - 2);
    }
    if (d > 0 && n >= lo && ab >= 2.0L - 1e-12L && psi_of(x, d) >= 1 - 1e-9L) { printf("%lld\n", n); cnt++; }
    // bound for extensions (raise exponents and/or add primes)
    ld B = (ld)hi / n; ld abu = abmax; int m = d; ld xs[60];
    for (int i = 0; i < d; i++) xs[i] = xm[i];
    ld prodq = 1; int j = pi;
    while (j < np && prodq * P[j] <= B) { prodq *= P[j]; abu *= (ld)P[j] / (P[j] - 1); xs[m++] = 1.0L / (P[j] - 2); j++; }
    if (abu < 2.0L - 1e-9L || psi_of(xs, m) < 1 - 1e-9L) return;
    // raise exponent of last prime
    if (d > 0) {
        int p = ps[d - 1];
        if ((ld)n * p < hi) {
            ld pp = powl(p, es[d - 1]);
            ld fo = (pp * p - 1) / (pp * (p - 1)), fn = (pp * p * p - 1) / (pp * p * (p - 1));
            es[d - 1]++; dfs(pi, n * p, ab / fo * fn, abmax); es[d - 1]--;
        }
    }
    // add new prime
    int k;
    for (k = pi; k < np; k++) {
        int q = P[k];
        if ((ld)n * q >= hi) break;
        // quick bound for this choice and all later ones: smallest is q itself
        ps[d] = q; es[d] = 1; d++;
        dfs(k + 1, n * q, ab * (q + 1) / q, abmax * q / (q - 1));
        d--;
        // if even adding q now gives no hope, larger q give less: check bound with primes from k+1
        ld B2 = (ld)hi / n; ld abu2 = abmax; int m2 = d; ld xs2[60]; for (int i = 0; i < d; i++) xs2[i] = xm[i];
        ld pq = 1; int jj = k + 1;
        while (jj < np && pq * P[jj] <= B2) { pq *= P[jj]; abu2 *= (ld)P[jj] / (P[jj] - 1); xs2[m2++] = 1.0L / (P[jj] - 2); jj++; }
        if (abu2 < 2.0L - 1e-9L || psi_of(xs2, m2) < 1 - 1e-9L) break;
    }
    if (k == np) warn++;
}
int main(int argc, char **argv) {
    lo = atoll(argv[1]); hi = atoll(argv[2]);
    int L = 15000000; char *s = calloc(L, 1);
    for (int i = 2; i < L; i++) if (!s[i]) { if (i > 2) P[np++] = i; for (long long j = (long long)i * i; j < L; j += i) s[j] = 1; if (np >= 999999) break; }
    dfs(0, 1, 1.0L, 1.0L);
    fprintf(stderr, "count %lld primes %d (max %d) list-exhausted %lld\n", cnt, np, P[np-1], warn);
}
