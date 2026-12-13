// Type-B search by the invariant k = d r s (notes/xi5-pell.md §3).  For an integer target tau and a prime p:
// type-B data with centre tau mod P = p^j (P | A + tau W, 4dAW = gP + 1, A + W = r g) satisfy
//   A^2 - T A W + tau W^2 = -r s,   T = 4k - tau - 1,  k = d r s,                       (B3)
// and conversely (B3) with r | A + W and s | A + tau W gives type-B data with P = (A + tau W)/s.
// For k >= k0(tau), (A, W) = e (x, y) with x/y a convergent of a root of t^2 - T t + tau (Legendre).
// This program enumerates, for every k in [k1, k2], all convergents x/y of both roots with
// e (x + tau y) <= k * p^J, and every e, d, r, s with e^2 |f(x,y)| = r s = k/d, and reports the
// solutions with P = (A + tau W)/s a power of p (>= p).  Arithmetic is unsigned 128-bit; f is computed
// mod 2^128 (its true value is small).  Usage: xi_bconv p tau k1 k2 J
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned __int128 u128; typedef __int128 i128; typedef unsigned long long u64; typedef long long ll;
static u64 isqrt(u64 n){ u64 r = (u64)sqrtl((long double)n); while (r * r > n) r--; while ((r + 1) * (r + 1) <= n) r++; return r; }
static void pr(u128 v, char *b){ char t[48]; int k = 0; do { t[k++] = '0' + (int)(v % 10); v /= 10; } while (v); for (int i = 0; i < k; i++) b[i] = t[k - 1 - i]; b[k] = 0; }
static i128 fdiv(i128 a, i128 b){ i128 q = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) q--; return q; }
static u64 p, tau; static int J; static u128 pJ;
static int anyp = 0; static u64 pmax = 0;
static u64 mulmod(u64 a, u64 b, u64 m){ return (u64)((u128)a * b % m); }
static u64 powmod(u64 a, u64 e, u64 m){ u64 r = 1; a %= m; while (e){ if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; } return r; }
static int isprime_u128(u128 nn){ if (nn < 2 || nn >> 64) return 0; u64 n = (u64)nn;   // deterministic Miller-Rabin for 64-bit n
  static const u64 B[12] = {2,3,5,7,11,13,17,19,23,29,31,37}; for (int i = 0; i < 12; i++){ if (n == B[i]) return 1; if (n % B[i] == 0) return 0; }
  u64 d = n - 1; int r = 0; while (!(d & 1)){ d >>= 1; r++; }
  for (int i = 0; i < 12; i++){ u64 x = powmod(B[i], d, n); if (x == 1 || x == n - 1) continue; int ok = 0;
    for (int t = 1; t < r; t++){ x = mulmod(x, x, n); if (x == n - 1){ ok = 1; break; } } if (!ok) return 0; }
  return 1; }
static ll nskip = 0; static ll nconv = 0, nsol = 0, nhit = 0; static int vmax = 0; static ll vhist[64];
static void sol(u64 k, u64 e, u128 x, u128 y, u64 m0){          // f(x, y) = -m0, x/y in lowest terms
  for (; e * e * m0 <= k; e++) { u64 m = e * e * m0; if (k % m) continue; u64 d = k / m;
    u128 A = e * x, W = e * y, S1 = A + W, S2 = A + (u128)tau * W;
    for (u64 r = 1; r <= m; r++) { if (m % r) continue; u64 s = m / r;
      if (S1 % r || S2 % s) continue;
      u128 P = S2 / s; nsol++;
      // full check of the type-B data: g = (A + W)/r, 4dAW = gP + 1
      u128 g = S1 / r; if ((u128)4 * d * A * W != g * P + 1) { fprintf(stderr, "identity failed k=%llu\n", (u64)k); exit(1); }
      int v = 0; u128 Q = P; while (Q % p == 0) { Q /= p; v++; } vhist[v]++; if (v > vmax) vmax = v;
      if (getenv("ALLSOL")) { char bA[48], bW[48], bP[48]; pr(A, bA); pr(W, bW); pr(P, bP); printf("SOL k=%llu d=%llu r=%llu s=%llu A=%s W=%s P=%s v=%d\n", k, d, r, s, bA, bW, bP, v); }
      if (anyp && getenv("QSQ")) { if (P > 1 && P <= pmax) { static const u64 QL[] = {13,17,37,47,53,67,73,83,97,103,107,113,127,137,157,163,167,173,193,197}; for (int qi = 0; qi < 20; qi++) { u64 q = QL[qi]; if ((u64)P % q) continue; u64 y2 = (u64)P / q; u64 y = isqrt(y2); if (y * y == y2 && y > 1 && y % q) { nhit++; printf("QSQ q=%llu y=%llu P=%llu k=%llu d=%llu r=%llu s=%llu A=%llu W=%llu\n", q, y, (u64)P, k, d, r, s, (u64)A, (u64)W); } } } continue; }
      if (anyp) { if (P > 1 && P <= pmax && isprime_u128(P)) { nhit++; printf("PRIME k=%llu d=%llu r=%llu s=%llu P=%llu A=%llu W=%llu g=%llu\n", k, d, r, s, (u64)P, (u64)A, (u64)W, (u64)g); } continue; }
      if (Q == 1 && v >= 1) { char bA[48], bW[48], bg[48]; pr(A, bA); pr(W, bW); pr(g, bg); nhit++;
        printf("HIT p=%llu tau=%llu j=%d k=%llu d=%llu r=%llu s=%llu A=%s W=%s g=%s\n", p, tau, v, k, d, r, s, bA, bW, bg); fflush(stdout); }
    } } }
// continued fraction of (P0 + sqrt(D))/Q0 with Q0 | D - P0^2; convergents x/y; for root 'minus' the number is 1/theta
static void run(u64 k, i128 P0, i128 Q0, u64 D, int flip){
  u64 sD = isqrt(D); u128 bound = (u128)k * pJ;
  u128 x1 = 1, x0 = 0, y1 = 0, y0 = 1;          // h_{-1}=1, h_{-2}=0, k_{-1}=0, k_{-2}=1
  i128 Pn = P0, Qn = Q0;
  for (int it = 0; it < 100000; it++) {
    i128 a = Qn > 0 ? fdiv(Pn + (i128)sD, Qn) : fdiv(-Pn - (i128)sD - 1, -Qn);   // floor((Pn + sqrt D)/Qn), sqrt D irrational
    if (a < 0) { fprintf(stderr, "negative partial quotient\n"); exit(1); }
    if ((long double)a * (long double)x1 > 1e37L || (long double)a * (long double)y1 > 1e37L) break;   // past the bound anyway
    u128 x2 = (u128)a * x1 + x0, y2 = (u128)a * y1 + y0; x0 = x1; x1 = x2; y0 = y1; y1 = y2;
    u128 X = flip ? y1 : x1, Y = flip ? x1 : y1;   // convergent X/Y of theta
    if (X + (u128)tau * Y > bound) break;
    nconv++;
    if (X > 0 && Y > 0) { u128 T = 4 * (u128)k - tau - 1; u128 f = X * X - T * X * Y + (u128)tau * Y * Y; i128 fs = (i128)f;
      if (fs < 0 && -fs <= (i128)k) sol(k, 1, X, Y, (u64)(-fs)); }
    i128 Pn1 = a * Qn - Pn; i128 Qn1 = ((i128)D - Pn1 * Pn1) / Qn; Pn = Pn1; Qn = Qn1;
  } }
int main(int argc, char **argv){
  if (argc < 6) { fprintf(stderr, "usage: xi_bconv p tau k1 k2 J\n"); return 1; }
  p = strtoull(argv[1], 0, 10); tau = strtoull(argv[2], 0, 10); u64 k1 = strtoull(argv[3], 0, 10), k2 = strtoull(argv[4], 0, 10); J = atoi(argv[5]);
  pJ = 1; for (int i = 0; i < J; i++) pJ *= p;
  if (getenv("PMAX")) { anyp = 1; pmax = strtoull(getenv("PMAX"), 0, 10); pJ = pmax; }
  if ((long double)k2 * (long double)pJ * 8 > 1e37L) { fprintf(stderr, "bound too large for 128 bits\n"); return 1; }
  for (u64 k = k1; k <= k2; k++) {
    i128 T = 4 * (i128)k - tau - 1; i128 D = T * T - 4 * (i128)tau;
    u64 sq = D > 0 ? isqrt((u64)D) : 0;
    // D <= 0 or T <= 0: f(x, y) = x^2 - T x y + tau y^2 >= 0 for x, y > 0, so f = -rs < 0 has no solution
    if (T <= 0) continue;
    if (D <= 0) continue;
    if (sq * sq == (u64)D) {   // f = (x - th1 y)(x - th2 y) splits: (2x - (T+q) y)(2x - (T-q) y) = -4 m for m = rs | k
      ll q = (ll)sq;
      for (u64 m = 1; m <= k; m++) { if (k % m) continue; ll N = -4 * (ll)m;
        for (ll u1 = -4 * (ll)m; u1 <= 4 * (ll)m; u1++) { if (!u1 || N % u1) continue; ll u2 = N / u1;
          if ((u2 - u1) % (2 * q)) continue; ll y = (u2 - u1) / (2 * q); if (y <= 0) continue;
          ll xx = u1 + (T + q) * y; if (xx % 2) continue; ll x = xx / 2; if (x <= 0) continue;
          // (x, y) = e (x', y'): pass the primitive part with e = gcd
          ll a = x, b = y; while (b) { ll t = a % b; a = b; b = t; } ll e = a; u64 m0 = m / (e * e);
          if (m0 * e * e != m) continue; sol(k, (u64)e, (u128)(x / e), (u128)(y / e), m0); } }
      continue; }
    if (2 * (long double)k + 0.5L > sqrtl((long double)D)) { fprintf(stderr, "k=%llu: Legendre bound fails, skipped\n", k); nskip++; continue; }
    run(k, T, 2, (u64)D, 0);              // theta+ = (T + sqrt D)/2
    run(k, T, 2 * (i128)tau, (u64)D, 1);  // theta- = 2 tau/(T + sqrt D): convergents of 1/theta- flipped
  }
  printf("p=%llu tau=%llu k=%llu..%llu J=%d convergents=%lld solutions=%lld hits=%lld max_v=%d\n", p, tau, k1, k2, J, nconv, nsol, nhit, vmax);
  printf("skipped k (no proof of completeness): %lld\n", nskip); printf("v_p(P) histogram:"); for (int v = 0; v <= vmax; v++) printf(" %d:%lld", v, vhist[v]); printf("\n");
  return 0; }
