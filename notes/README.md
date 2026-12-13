# Research notes

Search data and mathematics about the limits of the covering method. Nothing here is part of
the compared theorems. Labels in each note: Lean, paper, computed, heuristic.

| note | brief | what it is about |
|---|---|---|
| `hard-cores.md`, `hard-cores.json` | 6 | the hard cores H_p mod 840·p, p = 11..61 (computed) |
| `frontier-theory.md` | 3 | near-squares; the points ξ(u); ξ₅ at 17 in no family class with v₁₇(m) ≤ 5 (computed; now proved in Lean on `delegate/xi5-lean`) |
| `xi5-all-levels.md` | 9 | type ab excluded at every level (paper + computed); B and ad excluded to v₁₇ ≤ 13 and v₁₇(4a²d) ≤ 18 (computed) |
| `xi5-pell.md` | 11 | types B and ad for ξ₅: Pell orbits; B excluded for drs ≤ 10⁸ to level 22, small orbits to 2·10⁴⁷; ad box d₁ ≤ 200, s ≤ 100 to level 40 (computed); route-1 congruence obstructions fail for B |
| `per-prime.md`, `per-prime-data/` | 15 | least witnesses of all hard-class primes below 10¹¹ (computed); witness ab ≥ least non-residue (paper); literature on per-prime attacks |
| `limit-set.md`, `limit-set-data/` | 13 | the set X: two-prime points, single-prime slices p ≤ 43, conjectured shape, certificates for the easy direction, integer criterion (computed; `least_witness13.c` is Brief 13's version) |
| `xi5-ab-all.md` | 17 | type ab at every level for ξ(τ), 1 ≤ τ ≤ 7: now Lean on main (`Xi5/ABAll.lean`) |
| `hard-primes.md`, `hard-primes-data/` | 22 | explicit witness family G_ℓ (ab ≤ 6ℓ, paper); exact obstruction W_ℓ via (★) (paper + computed); ℓ ≤ 61 split G ⊔ W ⊔ P; check on all primes < 10¹¹ |
| `x-1113.md`, `x-1113-data/` | 24 | η = (2 at 11, 2 at 13, 1 elsewhere) is covered (II3 class mod 12,670,944); 11 other {11,13} survivors to level (3,3), incomplete; x1113.c with per-type deficits |
| `preprints.md` | 30 | the two Nov 2026 density preprints: Dahan (5/7) has a gap in Prop. 7.7; Trybushnyi (3/4) holds up on the parts read, Lean package on Zenodo not built here |
| `p-residues.md`, `p-residues-data/` | 27, 49 | the undecided P residues: real hard points need a second special prime; all 18 now have explicit candidate points (ℓ = 59 via the prime 2, Brief 49), excluded at all levels for one-sided classes (paper + computed) and for split classes with T-parts ≤ 10¹² (computed, bounded; `pr_split2.c`); none settled |
| `cond-families.md`, `cond-families-data/` | 31 | divisor-conditional witness families C(T,e,a); greedy cover of all hard primes < 10⁹ by 33 conditions; under Schinzel's H no finite list suffices (least e unbounded) |
| `conditional.md` | 52 | literature scout: no standard hypothesis (GRH, EH, Hooley, Chowla/Elliott) is known to give ES for every prime; GRH/H/sieves give obstructions; (H_e) stays the target; G-chain heuristic (computed) |
| `sunit.md`, `sunit-data/` | 34 | one P residue (ℓ = 23, s = 19): strip lemma (each fixed T-part is finite, paper); strips searched to 7⁵ and 23³; not decided; Baker+LLL needs a bound on auxiliary parameters first |
| `consistency.md`, `consistency-data/` | 47 | Brief 39's Lean table (τ ≤ 13) against Briefs 13 and 22 for ℓ ≤ 61: no disagreement; every exceptional pair (ℓ ≥ 5, ℓ ∤ τ) is covered by an explicit witness (computed, verified) |
| `xi5-ad.md`, `xi5-ad-data/` | 21 | type ad for ξ₅: symmetric reduction (paper); level 2 bounded, p < ~6τ³ (paper); transfer test empty at level 2; no congruence obstruction mod 17²⁰·N′ for N′ ≤ 200 except 5 moduli (computed) |
| `xi5-fresh.md` | 41 | literature scouting for ξ₅ types B, ad: no viable method; parametric-family route tested and fails (works only for k ≡ 4 mod 5, which carries none of the relevant orbits) |
| `half-sieve.md`, `half-sieve-data/` | 57 | unconditional (semi-linear sieve + Bombieri–Vinogradov, paper): for each fixed e ≡ 3 (mod 4), ≫ x/(log x)^{3/2} hard primes have no kind-2 witness using e; same for kind 1 alone; both kinds or two e's at once fail unconditionally (κ = 1), plausible under EH (sketch) |
| `a-one.md`, `a-one-data/` | 60 | does ES(p) give an a = 1 condition C(T,e,1)? Not proved; e = 3 case and factorisation forms (paper); for all hard primes < 10¹⁰ the least a = 1 e equals the least e for 99.6% of them, max 143 (computed) |
| `he-model.md`, `he-model-data/` | 66 | random model for e1 (least e with an a = 1 condition): fits the < 10¹⁰ data; predicts max e1 over p ≤ x ≈ 87–107 (10¹⁰), 191–215 (10²⁰), 331–351 (10³⁰), asymptotically (ln x)^{2 ln 2 + o(1)}: consistent with (log p)^C, C > 2 ln 2, not with O(log p) (model + heuristic) |
| `he-almost-all.md`, `he-almost-all-data/` | 73 | (H_e) for almost all hard primes with **bounded** e (paper, upper-bound sieve, effective): failures of C(T,e,1) for all e ∈ S are ≪ x/(log x)^{1+2σ(S)}, σ = Σ1/φ(e); e = 3 alone leaves O(π(x)/log x); any power of log with fixed E_A (E₃ = 27); growing-e version sketched; check to 10⁸ (computed); comparison with Trybushnyi |
| `zlists.md`, `zlists-data/` | 46 | exact Z-lists of (★) and exceptional primes for every τ ≤ 200 (computed; reproduces Brief 39's Lean table for τ ≤ 13); hard at every ℓ ∤ 2τ exactly for the squares; largest exceptional ℓ ≈ τ²/4 from the family Z = (τ²+6τ+1)/4 |
| `nonres.md` | 55 | proof (paper + Lean on `delegate/nonres`) that ℓ^t in the Z-list of (★) (ℓ odd prime) forces t odd and τ a non-residue mod ℓ; J(Z \| 4kab−1) = −1 for every Z; so every square τ is hard at every odd ℓ ∤ τ (Lean) |
| `sharp-bound.md` | 59 | sharp bounds for (★): max Z = (τ+1)(3τ+1)/4 (Lean, attained for τ ≡ 3 mod 4), (τ+2)(2τ+1)/4 for τ ≢ 3 (Lean); odd Z prime to a ≤ (τ²+6τ+1)/4, so max E(τ) ≤ (τ²+6τ+1)/4 (paper τ ≥ 7, computed τ ≤ 200) |
| `nonsq.md`, `nonsq-data/` | 64 | converse of Brief 55: Z-list = Type II-like divisor condition (Lemma 1, paper); every τ ≡ 2, 3 (4), 5 (8), 8, 12 (16) has an exceptional prime ≤ 2τ+1 (paper, elementary); non-squares without one are O_A(x/(log x)^A) (paper, large sieve); every non-square τ ≤ 10⁸ has one (computed-bounded); τ ≡ 1 (8), 0, 4 (16) open |
| `nonsq-b.md`, `nonsq-b-data/` | 68 | class B of Brief 64: Lemma A (Type II family j = 4abk − 1); exactly 11 "full" residues r (paper; only ones for p, q ≤ 100, computed-bounded); Thm 4: τ resolved when (−pq/N*) = −1 for N = qτ + p; class B covered when τ ≡ 2 (3), (τ/7) = −1, (τ/15) = −1 or τ ≡ 20 (32) (11/15, paper), ≈ 89% with all forms (computed); no-go for character arguments (paper); τ → τ/4 false (computed) |
| `g-share.md`, `g-share-data/` | 71 | share of hard primes < 10¹⁰ covered by Lean theorems through residues: `G_general` with ℓ ≤ 61 / 10³ / 10⁴ covers 93.96 / 99.922 / 99.9984 %; with `salez_892371480` all but 29 of 14.2M; 40,238,641 is in no G_ℓ at all (computed + elementary bound) |
| `no-g.md`, `no-g-data/` | 75 | primes in no G_ℓ: characterisation by prime factors of p + e, ep + 1 in classes R_e mod e (paper); G_ℓ ⊂ non-residues, hits need a non-residue cofactor (paper); exactly one such prime below 10¹¹, 40,238,641 (computed, two independent methods); infinitude open (not via H or a sieve), density zero (paper), heuristically finite; G with prime ℓ is a dead end, the composite version is the a ∣ 6 / (H_e) route |
| `tau-theory.md` | 84 | internal write-up of the τ-theory (Briefs 17, 32–81): definitions, (★) and Z-lists, the main theorems with Lean names and hypotheses (exceptional = covered, sharp bounds, squares vs non-squares, τ ≤ 100, ℓ = 2, 3), paper/computed parts, open problems; statements checked on main fa8114f and the 74/79/81 branches |
| `he-records.md`, `he-records-data/` | 82 | anatomy of the 200 hard primes < 10¹⁰ with largest e1: (q/e) = (q/p) for every prime q \| N_T(e) (paper), so Brief 57's obstruction is "N_T(e) composed of residues mod p"; 73% of failures are of that kind; the hardest primes have many small residues (n₂ median 19 vs 13); forcing it = Prop. 3 under H (fixed E), ≈ 2 log p/log log p under uniform Bateman–Horn (heuristic), nothing unconditional (computed + paper) |
| `prime-powers.md`, `prime-powers-data/` | 2 | refining the p = 13 survivors by prime powers (computed, bounded) |

The scripts are in `scripts/analysis/`. The parity rules of `frontier-theory.md` §3 are proved
in Lean on main (`optimality/Optimality/Parity.lean`).
