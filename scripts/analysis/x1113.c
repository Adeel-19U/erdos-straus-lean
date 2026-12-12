// Brief 24 (x1113.c): how close the family classes come to ONE two-prime point eta = (u0 at p, v0 at q,
// 1 at every other prime), e.g. eta = (2 at 11, 2 at 13).  Derived from limit_set.c (Brief 13): same
// enumeration of the five parameter types, but no survivor grid.  For every centre (c_p mod p^j, c_q mod q^k)
// of a class of level (j, k) it records the agreement a = min(j, v_p(c_p - u0)), b = min(k, v_q(c_q - v0))
// and the deficit (j - a) + (k - b); the class contains eta iff the deficit is 0.
// New: type adT, a targeted type-ad search (y restricted to the residue classes that give agreement
// >= (a, b) with (j - a) + (k - b) = TOL), as xi5-all-levels.md §5.2.  It finds exactly the type-ad
// centres of deficit <= TOL; checked against the untargeted search at lower levels.
// usage: x1113 p q J K u0 v0     env: TYPES=ab,ad,adT,B,mx3a,mx3b,mx2a,mx2b (default all but ad)
//        ONLY_TOP=1 (level (J,K) only), TOL=t (adT tolerance, default 2), NOPARITY=1 as below.
//
// ---- original header of limit_set.c:
// Brief 13: survivor sets for points that are u at p, v at q and 1 at every other prime.
// (q = 0: the single-prime points xi(u) of notes/frontier-theory.md §5.)
//
// S = {p, q}.  A family class r mod m contains such a point iff r = 1 mod m'' (the S-free part of m)
// and r = (u, v) at the S-part of m.  notes/limit-set.md §2 reduces the seven families to five
// parameter types (L = S-part on the side of the small pair, R = S-part of the large parameter):
//   ab   (II1, I4, I2 with f S-free)          a = A a1, b = B b1, AB = L, e = 4 a1 b1 k - 1, e | a + b
//                                             centres -e, -1/e mod L
//   ad   (I1, II3 with e S-free, I3 f S-free)  a = A a1, d = D d1, AD = L, f | 4a^2 d + 1, f = -1 mod 4 a1 d1
//                                             centres -f, -h mod L       (D squarefree; D != 1 by parity, §2.3)
//   B    (II2, II3/I2/I3 with L = 1)          g | 4a^2 d + 1, 4ad | gR + 1      centre -4a^2 d mod R (I3: square roots)
//   mx3  (II3, I3 with L, R both != 1)         a = A a', d = D d', AD = L, g | 4a^2 d + 1, 4a'd' | gR + 1
//                                             centre -gR mod L, and -4a^2 d (II3) or its square roots (I3) mod R
//   mx2  (I2 with L, R both != 1)              a = A a', c = C c', AC = L, g | a + c, 4a'c' | gR + 1
//                                             centre -gR mod L, -c/a mod R
// a1, b1, d1, a', c', d', g are S-free.  Bounds are proved in the note (§2.4); every parameter set is
// re-checked against its defining conditions before it is used.  Search guide only, not a proof.
//
// usage: limit_set p q J K [dumpfile]      levels v_p <= J, v_q <= K   (q = 0 for one prime, then K = 0)
// env NOPARITY=1: also search D = 1 in type ad (cross-check of the parity lemma).
// output: for every level (j, k), the number of surviving pairs (u mod p^j a non-residue mod p, v mod q^k a unit).
// dumpfile: one uint16 per cell (u mod p^J, v mod q^K), bit j*(K+1)+k set iff covered by a class of level (j, k).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
typedef long long ll; typedef unsigned long long ull; typedef __int128 LL; typedef unsigned __int128 ULL;

static ll p, q, J, K, PJ, QK, pp[40], qp[40], u0, v0;
#define MT 64
static int NTG = 1; static ll TU[MT], TV[MT];     // targets (u0, v0); env TARGETS="u,v;u,v;..." adds more
#define NT 7
static const char *tyname[NT] = {"ab", "ad", "B", "I3B", "mx3", "mx2", "adT"};
static unsigned char *seen[16][16][NT];
static ll ncent[16][16][NT];
static int best[MT][16][16][NT]; static ll nbest[MT][16][16][NT], hist[MT][16][16][NT][4]; static char exs[MT][16][16][NT][160];
static ll EX[6]; static int EXn; static const char *EXlab;      // parameters of the class being marked
static ll mdl(LL a, ll m){ LL r = a % m; return (ll)(r < 0 ? r + m : r); }
static ll gcdl(ll a, ll b){ if (a < 0) a = -a; if (b < 0) b = -b; while (b){ ll t = a % b; a = b; b = t; } return a; }
static ll inv(ll a, ll m){ if (m == 1) return 0; ll t = 0, nt = 1, r = m, nr = mdl(a, m);
  while (nr){ ll qq = r / nr, x = t - qq * nt; t = nt; nt = x; x = r - qq * nr; r = nr; nr = x; } if (r != 1) return -1; return mdl(t, m); }
static int sfree(ULL x){ return x % p != 0 && (q == 0 || x % q != 0); }
static void setex(const char *lab, int n, ll a0, ll a1, ll a2, ll a3, ll a4){ EXlab = lab; EXn = n; EX[0] = a0; EX[1] = a1; EX[2] = a2; EX[3] = a3; EX[4] = a4; }

// record the centre (cp mod p^j, cq mod q^k) at level (j, k)
static void mark(int j, int k, ll cp, ll cq, int ty){
  ll Pj = pp[j], Qk = qp[k]; cp = mdl(cp, Pj); cq = mdl(cq, Qk);
  if (cp % p == 0 && j) return; if (k && cq % q == 0) return;
  if (!seen[j][k][ty]) seen[j][k][ty] = calloc(Pj * Qk / 8 + 1, 1);
  ll idx = cp * Qk + cq; unsigned char *s = seen[j][k][ty];
  if (s[idx >> 3] & (1 << (idx & 7))) return; s[idx >> 3] |= 1 << (idx & 7); ncent[j][k][ty]++;
  for (int T = 0; T < NTG; T++) {
  int a = 0, b = 0; ll dp = mdl((LL)cp - TU[T], Pj), dq = mdl((LL)cq - TV[T], Qk);
  while (a < j && dp % pp[a + 1] == 0) a++; while (b < k && dq % qp[b + 1] == 0) b++;
  int d = (j - a) + (k - b); hist[T][j][k][ty][d < 3 ? d : 3]++;
  if (d < best[T][j][k][ty]) { best[T][j][k][ty] = d; nbest[T][j][k][ty] = 0;
    char *e = exs[T][j][k][ty]; int o = snprintf(e, 160, "%s (", EXlab ? EXlab : "?");
    for (int i = 0; i < EXn; i++) o += snprintf(e + o, 160 - o, i ? ", %lld" : "%lld", EX[i]);
    snprintf(e + o, 160 - o, "), centre (%lld, %lld), agreement (%d,%d)", cp, cq, a, b); }
  if (d == best[T][j][k][ty]) nbest[T][j][k][ty]++; }
}
// a residue c mod L = p^j q^k
static void markL(int j, int k, LL c, int ty){ mark(j, k, mdl(c, pp[j]), mdl(c, qp[k]), ty); }

// ---- factoring (Miller-Rabin + Pollard rho), as frontier_tree.c
static ull mulm(ull a, ull b, ull m){ return (ULL)a * b % m; }
static ull powm(ull a, ull e, ull m){ ull r = 1; a %= m; while (e){ if (e & 1) r = mulm(r, a, m); a = mulm(a, a, m); e >>= 1; } return r; }
static int isprime(ull n){ if (n < 2) return 0; static const ull sp[] = {2,3,5,7,11,13,17,19,23,29,31,37};
  for (int i = 0; i < 12; i++){ if (n % sp[i] == 0) return n == sp[i]; }
  ull d = n - 1; int s = 0; while (!(d & 1)) { d >>= 1; s++; }
  for (int i = 0; i < 12; i++){ ull x = powm(sp[i], d, n); if (x == 1 || x == n - 1) continue; int ok = 0;
    for (int r = 1; r < s; r++){ x = mulm(x, x, n); if (x == n - 1) { ok = 1; break; } } if (!ok) return 0; } return 1; }
static ull rho(ull n){ if (n % 2 == 0) return 2; for (ull c = 1;; c++){ ull x = 2, y = 2, d = 1;
    while (d == 1){ x = (mulm(x, x, n) + c) % n; y = (mulm(y, y, n) + c) % n; y = (mulm(y, y, n) + c) % n; d = (ull)gcdl((ll)(x > y ? x - y : y - x), (ll)n); }
    if (d != n) return d; } }
static int nfac; static ull fq[64]; static int fe[64];
static void addf(ull r){ for (int i = 0; i < nfac; i++) if (fq[i] == r) { fe[i]++; return; } fq[nfac] = r; fe[nfac++] = 1; }
static void fact(ull n){ if (n == 1) return; for (ull r = 2; r < 200 && r * r <= n; r++) while (n % r == 0) { addf(r); n /= r; }
  if (n == 1) return; if (isprime(n)) { addf(n); return; } ull d = rho(n); fact(d); fact(n / d); }
static ull DV[1 << 17];
static int divisors(ull n){ nfac = 0; fact(n); int k = 1; DV[0] = 1;
  for (int i = 0; i < nfac; i++){ int cur = k; ull r = 1; for (int e = 1; e <= fe[i]; e++){ r *= fq[i]; for (int z = 0; z < cur; z++) DV[k++] = DV[z] * r; } } return k; }

// square roots of a unit c mod l^e (l odd prime): 0 or 2 roots
static int sqrt_pp(ll c, ll l, int e, ll *out){ ll le = 1; for (int i = 0; i < e; i++) le *= l; c = mdl(c, le);
  if (e == 0) { out[0] = 0; return 1; }
  ll r = -1; for (ll t = 1; t < l; t++) if (t * t % l == c % l) { r = t; break; } if (r < 0) return 0;
  ll m = l; while (m < le) { ll m2 = m * l; ll f = mdl((LL)r * r - c, m2); ll iv = inv(mdl(2 * r, m2), m2); r = mdl((LL)r - (LL)f * iv, m2); m = m2; }
  out[0] = r; out[1] = le - r; return 2; }

// mark the R-side value x (residue mod R) together with the L-side residue cl mod L
// L = p^jl q^kl, R = p^jr q^kr (coprime: one of them is a power of p, the other of q, or one is 1)
static void mark2(int jl, int kl, LL cl, int jr, int kr, LL cr, int ty){
  int j = jl + jr, k = kl + kr; ll cp = jl ? mdl(cl, pp[jl]) : (jr ? mdl(cr, pp[jr]) : 0);
  ll cq = kl ? mdl(cl, qp[kl]) : (kr ? mdl(cr, qp[kr]) : 0); mark(j, k, cp, cq, ty); }
// R-side square roots (I3): roots of x^2 = c at each prime of R separately
static void mark_roots(int jl, int kl, LL cl, int jr, int kr, LL c, int ty){
  ll rp[2] = {0, 0}, rq[2] = {0, 0}; int np = 1, nq = 1;
  if (jr) { np = sqrt_pp(mdl(c, pp[jr]), p, jr, rp); if (!np) return; }
  if (kr) { nq = sqrt_pp(mdl(c, qp[kr]), q, kr, rq); if (!nq) return; }
  for (int i = 0; i < np; i++) for (int t = 0; t < nq; t++) {
    int j = jl + jr, k = kl + kr; ll cp = jl ? mdl(cl, pp[jl]) : (jr ? rp[i] : 0), cq = kl ? mdl(cl, qp[kl]) : (kr ? rq[t] : 0);
    mark(j, k, cp, cq, ty); } }

// ------------------------------------------------------------ type ab
static void type_ab(int j, int k){
  ll L = pp[j] * qp[k];
  for (int al = 0; al <= j; al++) for (int be = 0; be <= k; be++) {
    ll X = pp[al] * qp[be], Y = L / X;          // a = X a1 is the larger of a, b (the other ordering is the split (Y, X))
    for (ll s1 = 1; 4 * s1 <= 2 * X + 1; s1++) { if (!sfree(s1)) continue;      // s1 = b1
      for (ll kk = 1; 4 * s1 * kk <= 2 * X + 1; kk++) {
        ll cmax = (ll)(((LL)X + (LL)Y * s1) / (4 * s1 * kk - 1));
        for (ll c = 1; c <= cmax; c++) {
          LL den = (LL)4 * s1 * kk * c - X; if (den <= 0) continue;
          LL num = (LL)c + (LL)Y * s1; if (num % den) continue;
          ll a1 = (ll)(num / den), b1 = s1; if (!sfree(a1)) continue;
          LL a = (LL)X * a1, b = (LL)Y * b1, e = (LL)4 * a1 * b1 * kk - 1;
          if ((a + b) % e || (a + b) / e != c) { fprintf(stderr, "ab check failed\n"); continue; }
          if (gcdl((ll)(e % (8 * a1)), 4 * a1) != 1 || gcdl((ll)(e % b1), b1) != 1 && b1 > 1) continue;
          if (gcdl((ll)(e % L), L) != 1) continue;
          ll el = mdl(e, L); setex("ab a,b,e", 3, (ll)a, (ll)b, (ll)e, 0, 0); markL(j, k, -el, 0); markL(j, k, -inv(el, L), 0);
        } } } } }

// ------------------------------------------------------------ type ad
static int noparity;
static void type_ad(int j, int k){
  ll L = pp[j] * qp[k];
  for (int dp = 0; dp <= (j > 0); dp++) for (int dq = 0; dq <= (k > 0); dq++) {
    if (!dp && !dq && !noparity) continue;      // D = 1 impossible (parity lemma, note §2.3)
    ll D = (dp ? p : 1) * (dq ? q : 1), A = L / D; LL Q = (LL)A * A * D;
    for (ll x = 1; (LL)4 * x * x <= Q + 2 * x; x++) {
      for (ll d1 = 1; (LL)4 * d1 * x * x <= Q + 2 * x; d1++) { if (!sfree(d1)) continue;
        LL ylo = Q / ((LL)4 * d1 * x) + 1; if (ylo < x) ylo = x; LL yhi = (Q + x) / ((LL)4 * d1 * x - 1);
        for (LL y = ylo; y <= yhi; y++) {
          LL E = (LL)4 * d1 * x * y - Q; if (E <= 0) continue; if ((x + y) % E) continue;
          LL a1 = (x + y) / E; if (!sfree(a1)) continue;
          LL a = (LL)A * a1, d = (LL)D * d1, mp = (LL)4 * a1 * d1, f = mp * x - 1, h = mp * y - 1;
          if (f * h != 4 * a * a * d + 1) { fprintf(stderr, "ad check failed\n"); continue; }
          setex("ad a,d,f,h", 4, (ll)a, (ll)d, (ll)f, (ll)h, 0); markL(j, k, -mdl(f, L), 1); markL(j, k, -mdl(h, L), 1);
        } } } } }


// ------------------------------------------------------------ type ad, targeted at eta (Brief 24)
// f = 4 a1 d1 x - 1, h = 4 a1 d1 y - 1 with 4 d1 x y = Q + E, E | x + y (code of type_ad); then f = x/y and
// h = y/x mod L (f y E = Q(x + y) + x E and L | Q), so the centre -f (resp. -h) agrees with eta modulo L' iff
// y = -x/eta (resp. y = -eta x) mod L', for x, y prime to L'.  If p | x (p | L') then f = h = -1 mod p, centre 1,
// so no agreement at p.  Given (x, y), d1 = floor(Q / 4xy) + 1 is forced because 1 <= E <= x + y < 4xy.
static int TOL = 2; static ll adT_steps;
static void type_adT1(int j, int k);
static void type_adT(int j, int k){ for (int T = 0; T < NTG; T++) { u0 = TU[T]; v0 = TV[T]; type_adT1(j, k); } }
static void type_adT1(int j, int k){
  ll L = pp[j] * qp[k]; int tol = TOL < j + k ? TOL : j + k - 1;      // L' = 1 is never used
  for (int dp = 0; dp <= (j > 0); dp++) for (int dq = 0; dq <= (k > 0); dq++) {
    if (!dp && !dq && !noparity) continue;
    ll D = (dp ? p : 1) * (dq ? q : 1), A = L / D; LL Q = (LL)A * A * D;
    if (Q >> 62) { fprintf(stderr, "adT: Q too large\n"); exit(1); }
    for (int a = 0; a <= j; a++) for (int b = 0; b <= k; b++) { if ((j - a) + (k - b) != tol) continue;
      ll Lp = pp[a] * qp[b];
      ll e1 = (a ? mdl(u0, pp[a]) : 0), e2 = (b ? mdl(v0, qp[b]) : 0);             // eta mod L' by CRT
      ll eta = a && b ? mdl((LL)e1 + (LL)pp[a] * mdl((LL)(e2 - e1) * inv(pp[a] % qp[b], qp[b]), qp[b]), Lp) : (a ? e1 : e2);
      ll ieta = inv(eta, Lp);
      for (ull x = 1; (LL)4 * x * x <= Q + 2 * x; x++) {
        if ((a && x % p == 0) || (b && x % q == 0)) continue;
        ull ylo = x, yhi = (ull)((Q + x) / (4 * x - 1));
        ll r[2] = { mdl(-(LL)(x % Lp) * ieta, Lp), mdl(-(LL)eta * (ll)(x % Lp), Lp) };
        for (int t = 0; t < 2; t++) { if (t && r[1] == r[0]) break;
          for (ull y = ylo + mdl((LL)r[t] - (LL)(ylo % Lp), Lp); y <= yhi; y += Lp) { adT_steps++;
            ull fxy = 4 * x * y; ull d1 = (ull)Q / fxy + 1; ull E = d1 * fxy - (ull)Q;
            if ((x + y) % E) continue; ull a1 = (x + y) / E; if (!sfree(a1) || !sfree(d1)) continue;
            LL aa = (LL)A * a1, dd = (LL)D * d1, mp = (LL)4 * a1 * d1, f = mp * x - 1, h = mp * y - 1;
            if ((ULL)f * h != (ULL)4 * aa * aa * dd + 1) { fprintf(stderr, "adT check failed\n"); continue; }
            setex("ad a,d,f,h", 4, (ll)aa, (ll)dd, (ll)f, (ll)h, 0); markL(j, k, -mdl(f, L), 6); markL(j, k, -mdl(h, L), 6);
          } } } } } }

// ------------------------------------------------------------ type B (R = p^j q^k, L = 1)
static void type_B(int j, int k){
  ll R = pp[j] * qp[k];
  for (ll d = 1; 4 * d <= 2 * R + 1; d++) for (ll m0 = 1; 4 * d * m0 <= 2 * R + 1; m0++) {
    ull N = (ull)4 * d * m0 * m0 + 1; int nd = divisors(N); ll m4 = 4 * d * m0;
    for (int i = 0; i < nd; i++) { ull g = DV[i]; if (!sfree(g)) continue;
      LL t = (LL)g * R + 1; if (t % m4) continue; LL M0 = t / m4; if (M0 < m0 || ((LL)m0 + M0) % g) continue;
      LL as[2] = { m0, M0 };
      for (int s = 0; s < 2; s++) { LL a = as[s];
        if (((LL)g * R + 1) % ((LL)4 * a * d) || ((LL)4 * (a % g) % g * (a % g) % g * d % g + 1) % g) { fprintf(stderr, "B check failed\n"); continue; }
        setex("B a,d,g,R", 4, (ll)a, d, (ll)g, R, 0); LL c = -(LL)4 * mdl(a, R) % R * mdl(a, R) % R * d;
        markL(j, k, mdl(c, R), 2); mark_roots(0, 0, 0, j, k, mdl(c, R), 3); } } } }

// ------------------------------------------------------------ mixed II3 / I3
// L = prime power at one prime (jl, kl), R = power of the other (jr, kr).
static ll Rinv_tab[200000];       // t = m^{-1} mod R for m mod R (R <= 200000 here)
static void mx3_hit(int jl, int kl, ll A, ll D, int jr, int kr, ll R, ull a1, ull d1, ULL g){
  ll L = pp[jl] * qp[kl];
  if (!sfree(a1) || !sfree(d1) || g < 1 || !sfree(g)) return;
  ULL m = (ULL)4 * a1 * d1; if (((ULL)g * R + 1) % m) { fprintf(stderr, "mx3 check1 failed\n"); return; }
  // g | 4 a^2 d + 1 with a = A a1, d = D d1  (checked mod g)
  ULL ag = (ULL)A % g * (a1 % g) % g, t = (ULL)4 * ag % g * ag % g * ((ULL)D % g * (d1 % g) % g) % g;
  if ((t + 1) % g) { fprintf(stderr, "mx3 check2 failed\n"); return; }
  if (gcdl((ll)(((ULL)g * R) % (ULL)L), L) != 1) return;
  LL cl = -(LL)mdl((LL)((ULL)g % (ULL)L) * R, L);
  ll ar = mdl((LL)A * (ll)(a1 % (ULL)R), R), dr = mdl((LL)D * (ll)(d1 % (ULL)R), R);
  LL cr = -(LL)4 * ar % R * ar % R * dr; cr = mdl(cr, R);
  setex("mx3 A,a',D,d',gR", 5, A, (ll)a1, D, (ll)d1, (ll)(g * R)); mark2(jl, kl, cl, jr, kr, cr, 4); mark_roots(jl, kl, cl, jr, kr, cr, 4);
}
static void type_mx3(int jl, int kl, int jr, int kr){
  ll L = pp[jl] * qp[kl], R = pp[jr] * qp[kr]; ll lp = jl ? p : q, rp = jr ? p : q;
  for (ll i = 0; i < R; i++) Rinv_tab[i] = (i % rp) ? inv(i, R) : 0;
  for (int dd = 0; dd <= 1; dd++) { ll D = dd ? lp : 1, A = L / D; LL Kc = (LL)A * A * D;
    // case 2: 4 a' d' <= 2R + 1; g | 4 Kc a'^2 d' + 1, g = -1/R mod 4a'd'
    for (ull a1 = 1; 4 * a1 <= (ull)(2 * R + 1); a1++) { if (!sfree(a1)) continue;
      for (ull d1 = 1; 4 * a1 * d1 <= (ull)(2 * R + 1); d1++) { if (!sfree(d1)) continue;
        LL N = Kc * 4 * a1 * a1 * d1 + 1; if (N >> 63) { fprintf(stderr, "overflow\n"); exit(1); }
        int nd = divisors((ull)N); ull m = 4 * a1 * d1;
        for (int i = 0; i < nd; i++) { ull g = DV[i]; if (((ULL)g * R + 1) % m == 0) mx3_hit(jl, kl, A, D, jr, kr, R, a1, d1, g); } } }
    // case 1: 4 d' w <= 2 Kc R + 1; g | 4 d' w^2 + Kc, g = -1/R mod 4 d' w; a' = (gR + 1)/(4 d' w)
    LL lim = 2 * Kc * R + 1;
    for (ull d1 = 1; (LL)4 * d1 <= lim; d1++) { if (!sfree(d1)) continue;
      for (ull w = 1; (LL)4 * d1 * w <= lim; w++) { if (w % rp == 0) continue;
        ull m = 4 * d1 * w; ll t = Rinv_tab[m % R]; ULL g0 = ((ULL)t * m - 1) / R;     // g0 R = -1 mod m, g0 < m
        ULL Np = (ULL)4 * d1 * w * w + Kc; ull sq = (ull)sqrtl((long double)Np); while ((ULL)sq * sq > Np) sq--; while ((ULL)(sq + 1) * (sq + 1) <= Np) sq++;
        for (ULL g = g0 ? g0 : m; g <= sq; g += m) if (Np % g == 0) { ULL a1 = (g * R + 1) / m; mx3_hit(jl, kl, A, D, jr, kr, R, (ull)a1, d1, g); }
        ULL h0 = (ULL)mdl(-(LL)((ULL)Kc % m) * R, m);
        for (ULL h = h0 ? h0 : m; h <= sq; h += m) if (Np % h == 0) { ULL g = Np / h; if ((g * R + 1) % m == 0) { ULL a1 = (g * R + 1) / m; mx3_hit(jl, kl, A, D, jr, kr, R, (ull)a1, d1, g); } }
      } } } }

// ------------------------------------------------------------ mixed I2
static void mx2_hit(int jl, int kl, ll A, ll C, int jr, int kr, ll R, ull a1, ull c1, ULL g){
  ll L = pp[jl] * qp[kl];
  if (!sfree(a1) || !sfree(c1) || !sfree(g)) return;
  ULL m = (ULL)4 * a1 * c1; if (((ULL)g * R + 1) % m) { fprintf(stderr, "mx2 check1 failed\n"); return; }
  if (((ULL)A * a1 + (ULL)C * c1) % g) { fprintf(stderr, "mx2 check2 failed\n"); return; }
  if (gcdl((ll)(((ULL)g * R) % (ULL)L), L) != 1) return;
  LL cl = -(LL)mdl((LL)((ULL)g % (ULL)L) * R, L);
  ll ar = mdl((LL)A * (ll)(a1 % (ULL)R), R), cr0 = mdl((LL)C * (ll)(c1 % (ULL)R), R);
  ll iar = inv(ar, R); if (iar < 0) return;
  LL cr = mdl(-(LL)cr0 * iar, R);
  setex("mx2 A,a',C,c',gR", 5, A, (ll)a1, C, (ll)c1, (ll)(g * R)); mark2(jl, kl, cl, jr, kr, cr, 5); }
static void type_mx2(int jl, int kl, int jr, int kr){
  ll L = pp[jl] * qp[kl], R = pp[jr] * qp[kr]; ll rp = jr ? p : q;
  for (ll i = 0; i < R; i++) Rinv_tab[i] = (i % rp) ? inv(i, R) : 0;
  int lev = jl + kl; ll lp = jl ? p : q;
  for (int al = 0; al <= lev; al++) { ll A = 1; for (int i = 0; i < al; i++) A *= lp; ll C = L / A;
    for (int sw = 0; sw < 2; sw++) {          // sw 0: A a' <= C c', small variable a'; sw 1: roles of (A,a') and (C,c') exchanged
      ll As = sw ? C : A, Cs = sw ? A : C; LL lim = (LL)2 * Cs * R + 1;
      for (ull s = 1; (LL)4 * s <= lim; s++) { if (!sfree(s)) continue;
        for (ull w = 1; (LL)4 * s * w <= lim; w++) { if (w % rp == 0) continue;
          ull m = 4 * s * w; ll t = Rinv_tab[m % R]; ULL g0 = ((ULL)t * m - 1) / R;
          ULL N = (ULL)4 * As * s * s * w + Cs; ull sq = (ull)sqrtl((long double)N); while ((ULL)sq * sq > N) sq--; while ((ULL)(sq + 1) * (sq + 1) <= N) sq++;
          ULL gs[64]; int ng = 0;
          for (ULL g = g0 ? g0 : m; g <= sq; g += m) if (N % g == 0 && ng < 64) gs[ng++] = g;
          ULL h0 = (ULL)mdl(-(LL)((ULL)Cs % m) * R, m);
          for (ULL h = h0 ? h0 : m; h <= sq; h += m) if (N % h == 0 && ng < 64) { ULL g = N / h; if ((g * R + 1) % m == 0) gs[ng++] = g; }
          for (int i = 0; i < ng; i++) { ULL g = gs[i]; ULL o = (g * R + 1) / m;      // the other small variable
            if (!sw) mx2_hit(jl, kl, A, C, jr, kr, R, s, (ull)o, g); else mx2_hit(jl, kl, A, C, jr, kr, R, (ull)o, s, g); }
        } } } } }

static int want(const char *t){ const char *T = getenv("TYPES"); if (!T) return strcmp(t, "ad") != 0;
  size_t n = strlen(t); for (const char *c = T; (c = strstr(c, t)); c += n) if ((c == T || c[-1] == ',') && (c[n] == ',' || c[n] == 0)) return 1; return 0; }
#include <time.h>
#define RUN(name, call) do { if (want(name)) { clock_t c0 = clock(); call; fprintf(stderr, "  (%d,%d) %s %.1fs\n", j, k, name, (double)(clock() - c0) / CLOCKS_PER_SEC); } } while (0)
int main(int argc, char **argv){
  if (argc < 7) { fprintf(stderr, "usage: x1113 p q J K u0 v0\n"); return 1; }
  p = atoll(argv[1]); q = atoll(argv[2]); J = atoll(argv[3]); K = atoll(argv[4]); u0 = atoll(argv[5]); v0 = atoll(argv[6]); TU[0] = u0; TV[0] = v0;
  if (getenv("TARGETS")) { char *t = strdup(getenv("TARGETS")); for (char *tok = strtok(t, ";"); tok && NTG < MT; tok = strtok(0, ";")) { ll a, b; if (sscanf(tok, "%lld,%lld", &a, &b) == 2) { TU[NTG] = a; TV[NTG] = b; NTG++; } } }
  noparity = getenv("NOPARITY") != 0; if (getenv("TOL")) TOL = atoi(getenv("TOL")); int onlytop = getenv("ONLY_TOP") != 0;
  pp[0] = qp[0] = 1; for (int i = 1; i < 40; i++) { pp[i] = pp[i - 1] * p; qp[i] = qp[i - 1] * q; }
  for (int T = 0; T < MT; T++) for (int j = 0; j < 16; j++) for (int k = 0; k < 16; k++) for (int t = 0; t < NT; t++) best[T][j][k][t] = 99;
  for (int j = 0; j <= J; j++) for (int k = 0; k <= K; k++) { if (!j && !k) continue; if (onlytop && (j != J || k != K)) continue;
    RUN("ab", type_ab(j, k)); RUN("ad", type_ad(j, k)); RUN("adT", type_adT(j, k)); RUN("B", type_B(j, k));
    if (j && k) { RUN("mx3a", type_mx3(j, 0, 0, k)); RUN("mx3b", type_mx3(0, k, j, 0)); RUN("mx2a", type_mx2(j, 0, 0, k)); RUN("mx2b", type_mx2(0, k, j, 0)); } }
  for (int T = 0; T < NTG; T++) {
  printf("eta = (%lld at %lld, %lld at %lld); TYPES=%s TOL=%d\n", TU[T], p, TV[T], q, getenv("TYPES") ? getenv("TYPES") : "default", TOL);
  for (int j = 0; j <= J; j++) for (int k = 0; k <= K; k++) { if (!j && !k) continue; if (onlytop && (j != J || k != K)) continue;
    int bd = 99; for (int t = 0; t < NT; t++) if (best[T][j][k][t] < bd) bd = best[T][j][k][t];
    printf("level (%d,%d): min deficit %d%s\n", j, k, bd, bd == 0 ? "  ETA COVERED" : "");
    for (int t = 0; t < NT; t++) if (ncent[j][k][t])
      printf("  %-4s centres %lld, deficit hist [0:%lld 1:%lld 2:%lld 3+:%lld], min %d (x%lld) e.g. %s\n", tyname[t], ncent[j][k][t],
        hist[T][j][k][t][0], hist[T][j][k][t][1], hist[T][j][k][t][2], hist[T][j][k][t][3], best[T][j][k][t], nbest[T][j][k][t], exs[T][j][k][t]); } }
  if (adT_steps) printf("adT y-steps %lld\n", adT_steps);
  return 0; }
