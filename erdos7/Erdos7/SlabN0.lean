import Erdos7.SlabCert
import Erdos7.BFF2RangeCert

/-!
# Theorem B excludes `N₀ = 218,243,025` (Brief 129, cross-check of Brief 127)

`N₀ = 3³·5²·7·11·13·17·19` is BFF's frontier: `bff2Range 218243027 = false` (Brief 123), i.e. BFF II's forest bound
fails there (`g = 175089/85085 ≥ 2`). Theorem B (`SlabB.lean`, BFF slab removal + Shearer) with BFF's own
enlargement (`dropBFF 3`: a modulus with support exactly `{3, q}` and `v₃ = 1` drops the 3) gives
`y = (14, 13, 5, 9, 11, 15, 17)` and

  `Z(λ) = 1 − (74978/69615)λ + (404674/3828825)λ² − (131/109395)λ³`,   `Z(1) = 105124/3828825 > 0`,

exactly as in `notes/e7/beyond-bff.md` §5; positivity on `[0, 1]` is certified by Bernstein coefficients of degree 3.
So no system with distinct moduli `> 1`, all dividing `N₀`, covers `ℤ` (kernel time about 12 s).
-/

namespace Erdos7

/-- BFF's enlargement as a rule function: support exactly `[p₁, q]` drops `p₁` (when `v_{p₁} = 1`). -/
def dropBFF (p1 : ℕ) (S : List ℕ) : ℕ := if S.length == 2 && S.head? == some p1 then p1 else 0

/-- The factorisation of `N₀`. -/
def lN0 : List (ℕ × ℕ) := [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]

/-- The coefficients of `Z(λū)` at `N₀` (Brief 127's cubic). -/
theorem zP_N0 : zP (uOf lN0 (tblOf (dropBFF 3) lN0)) 7 (lN0.map Prod.fst) =
    [1, -74978 / 69615, 404674 / 3828825, -131 / 109395] := by decide +kernel

theorem slabCheck_218243025 : slabCheck 218243025 lN0 (dropBFF 3) 3 = true := by decide +kernel

/-- **No covering with distinct moduli `> 1` has all its moduli dividing `218,243,025`** (Theorem B). In particular
`218,243,025` is not the lcm of an odd covering; BFF's conditions I and II do not exclude it. -/
theorem not_covers_dvd_218243025 (S : CongSys) (hA : S.Admissible) (hdiv : ∀ i, S.m i ∣ 218243025) :
    ¬ S.Covers :=
  not_covers_of_slabCheck slabCheck_218243025 S hA hdiv

/-- With `lcm = 218,243,025`. -/
theorem not_covers_lcm_218243025 (S : CongSys) (hA : S.Admissible) (hn : S.lcmModuli = 218243025) :
    ¬ S.Covers :=
  not_covers_dvd_218243025 S hA fun i => hn ▸ S.dvd_lcmModuli i

/-- **Every covering with distinct odd moduli `> 1` has lcm at least 218,243,027** (one odd step past BFF's
frontier: `odd_covering_lcm_ge_218243025` plus Theorem B at `N₀`). -/
theorem odd_covering_lcm_ge_218243027 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    218243027 ≤ S.lcmModuli := by
  have h1 := odd_covering_lcm_ge_218243025 S hS hA hO
  have h2 : S.lcmModuli ≠ 218243025 := fun h => not_covers_lcm_218243025 S hA h hS
  have h3 := Nat.odd_iff.mp (S.odd_lcmModuli hO)
  omega

end Erdos7
