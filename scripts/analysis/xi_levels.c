// Targeted level search for one profinite point xi(tau) = (tau at p, 1 at every other prime).
// Decides, for each level j, whether tau mod P = p^j is a level-j centre of one of the three parameter
// types of notes/frontier-theory.md §5.1 (ab, B, ad).  Unlike frontier_point.c (O(P log P) for every
// type) the ab and B searches use the target residue to cut the parameter space:
//   ab: reduced to a1 = E c1 (mod Z), c1 (4 a1 k - 1) < 2Z, Z = p^(j - 2 al)          O(sqrt Z)
//   B : a^2 d = K (mod P) with 4ad <= 2P + 1 (smaller orientation), divisor test O(1)  O(sqrt P)
//   ad: x <= y, y in the two residue classes mod P fixed by x, d1 and D forced         O(17^al log P) for each al
//       (by Lemmas 2.2-2.3 of the notes only al = j - 1 is new at level j; AL selects it)
// The reductions and bounds are written out in notes/xi5-all-levels.md.  Every hit is re-checked
// against the defining conditions; nothing here is a proof.
//
// usage: xi_levels TYPE p j tau [tau ...]       TYPE = ab | B | ad | all
//        xi_levels scan p j                     every non-residue mod p^j as a target (cross-check)
//   env AL=<n> restricts the ad search to one value of al (for splitting a run).
//   env FAST=1 uses the faster ad loop (incremental residues and remainders; same output, see notes §5.2).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef long long ll; typedef unsigned long long u64; typedef __int128 i128; typedef unsigned __int128 u128;

static u64 p, P; static int J;
static u64 md(i128 a, u64 m){ i128 r = a % (i128)m; return (u64)(r < 0 ? r + m : r); }
static u64 mulm(u64 a, u64 b, u64 m){ return (u64)((u128)a * b % m); }
static u64 gcdu(u64 a, u64 b){ while (b){ u64 t = a % b; a = b; b = t; } return a; }
static u64 inv(u64 a, u64 m){ ll t = 0, nt = 1; ll r = (ll)m, nr = (ll)(a % m);
  while (nr){ ll q = r / nr, x = t - q * nt; t = nt; nt = x; x = r - q * nr; r = nr; nr = x; }
  if (r != 1) return 0; return (u64)(t < 0 ? t + (ll)m : t); }
static u64 isqrt128(u128 n){ u64 r = (u64)sqrtl((long double)n); while ((u128)r * r > n) r--; while ((u128)(r + 1) * (r + 1) <= n) r++; return r; }
static int legendre_p(u64 a){ a %= p; if (!a) return 0; u64 r = 1, b = a, e = (p - 1) / 2; while (e){ if (e & 1) r = r * b % p; b = b * b % p; e >>= 1; } return r == 1 ? 1 : -1; }
// square root mod P = p^j by Hensel lifting (p odd, a a unit square); returns one root
static u64 sqrtP(u64 a){ a %= P; u64 r0 = 0; for (u64 t = 1; t < p; t++) if (t * t % p == a % p) { r0 = t; break; }
  if (!r0) return 0; u64 r = r0, m = p;
  while (m < P){ u64 m2 = (m > P / m) ? P : m * m; if (m2 > P) m2 = P;   // lift mod m -> mod m^2 (capped at P)
    u64 f = md((i128)mulm(r, r, m2) - (i128)(a % m2), m2); u64 iv = inv(mulm(2, r, m2), m2);
    r = md((i128)r - (i128)mulm(f, iv, m2), m2); m = m2; }
  return r; }

static ll nhits = 0;
static void report(const char *ty, u64 tau, const char *params){ nhits++; printf("HIT j=%d tau=%llu type=%s %s\n", J, (unsigned long long)tau, ty, params); fflush(stdout); }

// ---------------------------------------------------------------- type ab (II1, I2A: centre -e; I4: centre -1/e)
// a = p^al a1, b = p^(j-al) b1, al <= j - al, p ∤ a1 b1, e = 4 a1 b1 k - 1, c e = a + b, gcd(e, 4ab) = 1.
// With Z = p^(j - 2al) and c = p^al c1:  a1 + Z b1 = c1 e,  b1 = (a1 + c1) / (4 a1 k c1 - Z),  c1 (4 a1 k - 1) < 2Z,
// and e = E (mod P) gives a1 = E c1 (mod Z).
static ll ab_shapes = 0;
static void ab_one(u64 tau, int al, u64 Z, u64 E, const char *nm, u64 a1, u64 c1){
  for (u64 k = 1; (u128)c1 * (4 * a1 * k - 1) < (u128)2 * Z; k++) {
    i128 W = (i128)4 * a1 * k * c1 - (i128)Z; if (W < 1) continue;
    if ((a1 + c1) % (u64)W) continue; u64 b1 = (a1 + c1) / (u64)W;
    if (a1 % p == 0 || b1 % p == 0) continue;
    u128 e = (u128)4 * a1 * b1 * k - 1;
    if ((u128)a1 + (u128)Z * b1 != (u128)c1 * e) { fprintf(stderr, "ab identity failed\n"); continue; }
    ab_shapes++;
    u64 em = (u64)(e % P);
    if (gcdu((u64)(e % (2 * p * a1)), 2 * p * a1) != 1 || gcdu((u64)(e % b1), b1) != 1 && b1 > 1) continue;
    if (em == E) { char buf[256]; sprintf(buf, "%s al=%d a1=%llu b1=%llu k=%llu c1=%llu e=%llu", nm, al,
        (unsigned long long)a1, (unsigned long long)b1, (unsigned long long)k, (unsigned long long)c1, (unsigned long long)e); report("ab", tau, buf); }
  } }
static void ab_search(u64 tau){
  u64 Es[2] = { md(-(i128)tau, P), md(-(i128)inv(tau, P), P) }; const char *nm[2] = { "II1/I2A(-e)", "I4(-1/e)" };
  for (int al = 0; 2 * al < J; al++) { u64 Z = 1; for (int i = 0; i < J - 2 * al; i++) Z *= p;
    for (int t = 0; t < 2; t++) { u64 E = Es[t] % Z, iE = inv(E, Z);
      u64 A0 = (u64)sqrt((double)Z / 2) + 1;
      for (u64 a1 = 1; a1 <= A0; a1++) { u64 c1 = mulm(a1, iE, Z); if (!c1) c1 = Z;
        if ((u128)c1 * (4 * a1 - 1) < (u128)2 * Z) ab_one(tau, al, Z, Es[t], nm[t], a1, c1); }
      u64 C0 = 2 * Z / (4 * A0 - 1) + 1;
      for (u64 c1 = 1; c1 <= C0; c1++) { u64 a1 = mulm(c1, E, Z); if (!a1) a1 = Z;
        if (a1 > A0 && (u128)c1 * (4 * a1 - 1) < (u128)2 * Z) ab_one(tau, al, Z, Es[t], nm[t], a1, c1); }
    } } }

// ---------------------------------------------------------------- type B (II2, II3B, I2B: centre -4a^2 d; I3B: u^2 = -4a^2 d)
// g | 4a^2 d + 1, p ∤ g, 4ad | gP + 1, w = (gP + 1)/(4ad), g | a + w.  Smaller orientation a <= w gives 4ad <= 2P + 1;
// the reflection a <-> w inverts the centre.  Target: -4a^2 d = C mod P for C in {tau, 1/tau, tau^2, 1/tau^2}.
static ll B_cands = 0;
static void B_check(u64 tau, u64 a, u64 d){
  B_cands++;
  u64 m4 = 4 * a * d; u128 N = (u128)4 * a * a * d + 1; u64 sq = isqrt128(N);
  u64 g0 = md(-(i128)inv(P % m4, m4), m4), h1 = md(-(i128)(P % m4), m4);
  // g | N with g = -1/P (mod 4ad) is the whole condition: then w = (gP+1)/(4ad) is an integer and
  // 4ad (a + w) = N + gP gives g | a + w (g is prime to 4ad).  The orientation a <= w means gP + 1 >= 4a^2 d.
  // The reflected centre -4 w^2 d is the inverse of -4 a^2 d mod P (w = 1/(4ad) mod P).
  u128 gs[16]; int ng = 0;
  for (u64 g = g0 ? g0 : m4; g <= sq; g += m4) if (N % g == 0 && ng < 16) gs[ng++] = g;
  for (u64 h = h1 ? h1 : m4; h <= sq; h += m4) if (N % h == 0 && ng < 16) gs[ng++] = N / h;
  for (int i = 0; i < ng; i++) { u128 g = gs[i]; if (g % p == 0) continue;
    if ((u64)(g % m4) != g0 % m4 || N % g) { fprintf(stderr, "B check failed\n"); continue; }
    if (g < (N - 2 + P - 1) / P) continue;                    // w >= a  <=>  g P >= 4a^2 d - 1
    u64 tau2 = mulm(tau, tau, P);
    u64 ca = md(-(i128)mulm(mulm(4 % P, mulm(a % P, a % P, P), P), d % P, P), P);
    u64 cw = inv(ca, P);
    char buf[256]; sprintf(buf, "a=%llu d=%llu g=%.6Le", (unsigned long long)a, (unsigned long long)d, (long double)g);
    if (ca == tau || cw == tau) report("B", tau, buf);
    if (ca == tau2 || cw == tau2) report("I3B", tau, buf);
  } }
static void B_search(u64 tau){
  u64 it = inv(tau, P); u64 Cs[4] = { tau % P, it, mulm(tau, tau, P), mulm(it, it, P) };
  u64 S = isqrt128(((u128)2 * P + 1) / 4); u64 i4 = inv(4, P);
  for (int ci = 0; ci < 4; ci++) { u64 K = md(-(i128)mulm(Cs[ci], i4, P), P);      // a^2 d = K
    if (ci == 1 && Cs[1] == Cs[0]) continue; if (ci == 3 && Cs[3] == Cs[2]) continue;
    for (u64 a = 1; a <= S; a++) { if (a % p == 0) continue; u64 ia = inv(a, P);
      u64 d = mulm(K, mulm(ia, ia, P), P); if (d && (u128)4 * a * d <= (u128)2 * P + 1) B_check(tau, a, d); }
    for (u64 d = 1; d <= S; d++) { if (d % p == 0) continue; u64 X = mulm(K, inv(d, P), P);
      if (legendre_p(X) != 1) continue; u64 r = sqrtP(X); u64 as[2] = { r, P - r };
      for (int s = 0; s < 2; s++) { u64 a = as[s]; if (a > S && (u128)4 * a * d <= (u128)2 * P + 1) B_check(tau, a, d); } }
  } }

// ---------------------------------------------------------------- type ad (I1, II3A, I3A: centres -f, -h)
// a = p^al a1, d = p^(j-al) d1, p ∤ a1 d1, Q = p^(al + j):  4 d1 x y = Q + D,  D | x + y,  a1 = (x + y)/D,
// m' = 4 a1 d1, f = m' x - 1, h = m' y - 1 (f h = 4a^2 d + 1).  f = x/y, h = y/x (mod P).
// Unordered pair x <= y, so 4x^2 - 2x <= Q and y <= (Q + x)/(4x - 1); centre tau needs y = -x/tau or y = -tau x (mod P).
static ll ad_sols = 0;
static inline u64 mod128_64(u128 a, u64 n){
#if defined(__x86_64__)
  u64 hi = (u64)(a >> 64), lo = (u64)a; if (hi < n) { u64 q, r; __asm__("divq %4" : "=a"(q), "=d"(r) : "a"(lo), "d"(hi), "rm"(n)); (void)q; return r; }
#endif
  return (u64)(a % n); }
static void pr128(char *b, u128 v){ char t[48]; int k = 0; do { t[k++] = '0' + (int)(v % 10); v /= 10; } while (v); for (int i = 0; i < k; i++) b[i] = t[k - 1 - i]; b[k] = 0; }
static void ad_hit(u64 tau, int al, u128 Q, u64 x, u128 y, u128 n, u128 D){
  // x <= y: y, a1 and d1 can exceed 2^64 once Q > 2^64, so everything here is 128-bit
  u128 sxy = (u128)x + y; if (sxy % D) return; u128 a1 = sxy / D; u128 d1 = (Q + D) / n;
  if (a1 % p == 0 || d1 % p == 0) return;
  if ((u128)4 * d1 * x * y != Q + D) { fprintf(stderr, "ad identity failed\n"); return; }
  ad_sols++;
  u64 mp = mulm(mulm(4 % P, (u64)(a1 % P), P), (u64)(d1 % P), P);
  u64 cf = md(1 - (i128)mulm(mp, x % P, P), P), ch = md(1 - (i128)mulm(mp, (u64)(y % P), P), P);
  if (cf == tau || ch == tau) { char by[48], bD[48], ba[48], bd[48], buf[320]; pr128(by, y); pr128(bD, D); pr128(ba, a1); pr128(bd, d1);
    sprintf(buf, "al=%d x=%llu y=%s D=%s a1=%s d1=%s", al, (unsigned long long)x, by, bD, ba, bd); report("ad", tau, buf); } }
static void ad_search(u64 *taus, int nt){
  const char *only = getenv("AL"); int al0 = 0, al1 = J; if (only) al0 = al1 = atoi(only);
  u64 itau[64]; for (int t = 0; t < nt; t++) itau[t] = inv(taus[t], P);
  for (int al = al0; al <= al1; al++) { u128 Q = 1; for (int i = 0; i < al + J; i++) Q *= p;
    ll iters = 0;
    for (u64 x = 1; (u128)4 * x * x - 2 * x <= Q; x++) { if (x % p == 0) continue;
      u128 ymax = (Q + x) / (4 * x - 1);
      for (int t = 0; t < nt; t++) { u64 rs[2] = { md(-(i128)mulm(x % P, itau[t], P), P), md(-(i128)mulm(x % P, taus[t], P), P) };
        for (int s = 0; s < 2; s++) { if (s == 1 && rs[1] == rs[0]) continue; u64 r = rs[s];
          u128 y = x + md((i128)r - (i128)(x % P), P);   // smallest y >= x with y = r mod P
          if (Q < ((u128)1 << 63)) {       // 64-bit path
            u64 q = (u64)Q, ym = (u64)ymax, yy = (u64)y;
            for (; yy <= ym; yy += P) { iters++; u64 n = 4 * x * yy; u64 D = n - q % n; if (D <= x + yy) ad_hit(taus[t], al, Q, x, yy, n, D); }
          } else {
            for (; y <= ymax; y += P) { iters++; u128 n = (u128)4 * x * y; u128 D = n - (n >> 64 ? Q % n : (u128)mod128_64(Q, (u64)n));
              if (D <= (u128)x + y) ad_hit(taus[t], al, Q, x, y, n, D); }
          }
        } } }
    fprintf(stderr, "ad j=%d al=%d done, %lld y-steps\n", J, al, iters);
  } }

// Same search, faster inner loop (env FAST=1): residues mod P updated by addition as x increases, and the
// remainder Q mod 4xy updated incrementally as y increases by P (the quotient changes slowly), with an exact
// recomputation whenever the update would need more than a few corrections.  Same hits, same y-steps.
static u128 divq128(u128 a, u128 n, u128 *q){        // exact a / n, a % n (n >= 1)
#if defined(__x86_64__)
  if (n >> 64 == 0 && (a >> 64) < (u64)n) { u64 hi = (u64)(a >> 64), lo = (u64)a, qq, r;
    __asm__("divq %4" : "=a"(qq), "=d"(r) : "a"(lo), "d"(hi), "rm"((u64)n)); *q = qq; return r; }
#endif
  if ((a >> 62) < n) {                                // quotient < 2^62: long double estimate, exact correction
    long double e = (long double)a / (long double)n; u128 qq = (u128)e; i128 r = (i128)(a - qq * n);
    while (r < 0) { r += (i128)n; qq--; } while ((u128)r >= n) { r -= (i128)n; qq++; } *q = qq; return (u128)r; }
  *q = a / n; return a % n; }
static void ad_search_fast(u64 *taus, int nt){
  const char *only = getenv("AL"); int al0 = 0, al1 = J; if (only) al0 = al1 = atoi(only);
  u64 itau[64]; for (int t = 0; t < nt; t++) itau[t] = inv(taus[t], P);
  for (int al = al0; al <= al1; al++) { u128 Q = 1; for (int i = 0; i < al + J; i++) Q *= p;
    ll iters = 0; u64 r[64][2]; for (int t = 0; t < nt; t++) r[t][0] = r[t][1] = 0;   // r = -x/tau, -tau x (mod P), x = 0
    u64 s1[64], s2[64]; for (int t = 0; t < nt; t++) { s1[t] = itau[t] % P; s2[t] = taus[t] % P; }
    u64 xm = 0;                                        // x mod p
    for (u64 x = 1; (u128)4 * x * x - 2 * x <= Q; x++) {
      for (int t = 0; t < nt; t++) { r[t][0] = r[t][0] >= s1[t] ? r[t][0] - s1[t] : r[t][0] + P - s1[t];
                                     r[t][1] = r[t][1] >= s2[t] ? r[t][1] - s2[t] : r[t][1] + P - s2[t]; }
      if (++xm == p) xm = 0; if (xm == 0) continue;
      u128 L = 4 * (u128)x - 1, Qx = Q + x, Dl = (u128)4 * x * P; u64 xP = x % P;
      for (int t = 0; t < nt; t++) for (int s = 0; s < 2; s++) { if (s == 1 && r[t][1] == r[t][0]) continue;
        u64 rr = r[t][s]; u128 y = x + (u128)(rr >= xP ? rr - xP : rr + P - xP);
        if (L * y > Qx) continue;
        u128 n = (u128)4 * x * y, q; i128 rem = (i128)divq128(Q, n, &q);
        for (;;) { iters++;
          u128 D = n - (u128)rem; if (D <= (u128)x + y) ad_hit(taus[t], al, Q, x, y, n, D);
          y += P; if (L * y > Qx) break; n += Dl;
          u128 qd = q * Dl;
          if (qd > 4 * n) { rem = (i128)divq128(Q, n, &q); continue; }
          rem -= (i128)qd; while (rem < 0) { rem += (i128)n; q--; }
        } } }
    fprintf(stderr, "ad j=%d al=%d done, %lld y-steps\n", J, al, iters);
  } }

int main(int argc, char **argv){
  if (argc < 4) { fprintf(stderr, "usage: xi_levels ab|B|ad|all|scan p j [tau ...]\n"); return 1; }
  const char *ty = argv[1]; p = strtoull(argv[2], 0, 10); J = atoi(argv[3]); P = 1; for (int i = 0; i < J; i++) P *= p;
  if (!strcmp(ty, "scan")) {   // every non-residue as a target; prints "u ab B I3B ad" flags (cross-check format)
    for (u64 u = 1; u < P; u++) { if (u % p == 0 || legendre_p(u) == 1) continue;
      ll h0 = nhits; int f[4] = {0,0,0,0};
      FILE *keep = stdout; stdout = fopen("/dev/null", "w");
      ll c = nhits; ab_search(u); f[0] = nhits > c; c = nhits; B_search(u); f[1] = nhits > c;
      c = nhits; ad_search(&u, 1); f[3] = nhits > c; fclose(stdout); stdout = keep; (void)h0;
      printf("%llu %d %d %d\n", (unsigned long long)u, f[0], f[1], f[3]); }
    return 0; }
  int nt = argc - 4; u64 taus[64]; for (int i = 0; i < nt; i++) taus[i] = md(strtoll(argv[4 + i], 0, 10), P);
  for (int i = 0; i < nt; i++) { if (taus[i] % p == 0) { fprintf(stderr, "tau must be a unit\n"); return 1; } }
  if (nt < 1 || nt > 64) { fprintf(stderr, "give 1 to 64 targets\n"); return 1; }
  if (!strcmp(ty, "ab") || !strcmp(ty, "all")) { for (int i = 0; i < nt; i++) ab_search(taus[i]); fprintf(stderr, "ab j=%d done (%lld shapes)\n", J, ab_shapes); }
  if (!strcmp(ty, "B") || !strcmp(ty, "all")) { for (int i = 0; i < nt; i++) B_search(taus[i]); fprintf(stderr, "B j=%d done (%lld candidates)\n", J, B_cands); }
  if (!strcmp(ty, "ad") || !strcmp(ty, "all")) { if (getenv("FAST")) ad_search_fast(taus, nt); else ad_search(taus, nt); fprintf(stderr, "ad j=%d done (%lld solutions met)\n", J, ad_sols); }
  printf("j=%d P=%llu targets:", J, (unsigned long long)P); for (int i = 0; i < nt; i++) printf(" %llu", (unsigned long long)taus[i]);
  printf("  type=%s  hits=%lld\n", ty, nhits);
  return 0; }
