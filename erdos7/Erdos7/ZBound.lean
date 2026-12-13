import Erdos7.ZRange4

/-!
# Every odd covering has lcm `> 100000` (Brief 104)

Each odd `n` with `945 ≤ n < 100000` satisfies `okN n` (kernel-checked in blocks in `ZRange1`–`ZRange4`): it is
deficient by the `√`-pairing bound (so excluded by Brief 98's `2 L ≤ σ(L)`), or `zcheck` certifies
`Z_{D(n)} > 0` on `[0, 1]` (so excluded by Shearer's bound, `CongSys.not_covers_of_divisors`). Below 945 the
density bound already excludes every odd `n` (`odd_covering_lcm_ge_945`).

This is weaker than the literature (Berger–Felzenbaum–Fraenkel 1987; Mian–Siddique's Lean proof of `> 10000` is the
previous certified bound); its value is that it is kernel-checked here.
-/

namespace Erdos7

theorem okN_of_odd_lt (n : ℕ) (h1 : 945 ≤ n) (h2 : n < 100001) (hodd : n % 2 = 1) :
    ∃ k, okN n k = true := by
  by_cases h0 : n < 5945
  · exact chkOddR_spec _ _ _ chkOddR_945 n (by omega) (by omega) (by omega)
  by_cases h1 : n < 10945
  · exact chkOddR_spec _ _ _ chkOddR_5945 n (by omega) (by omega) (by omega)
  by_cases h2 : n < 15945
  · exact chkOddR_spec _ _ _ chkOddR_10945 n (by omega) (by omega) (by omega)
  by_cases h3 : n < 20945
  · exact chkOddR_spec _ _ _ chkOddR_15945 n (by omega) (by omega) (by omega)
  by_cases h4 : n < 25945
  · exact chkOddR_spec _ _ _ chkOddR_20945 n (by omega) (by omega) (by omega)
  by_cases h5 : n < 30945
  · exact chkOddR_spec _ _ _ chkOddR_25945 n (by omega) (by omega) (by omega)
  by_cases h6 : n < 35945
  · exact chkOddR_spec _ _ _ chkOddR_30945 n (by omega) (by omega) (by omega)
  by_cases h7 : n < 40945
  · exact chkOddR_spec _ _ _ chkOddR_35945 n (by omega) (by omega) (by omega)
  by_cases h8 : n < 45945
  · exact chkOddR_spec _ _ _ chkOddR_40945 n (by omega) (by omega) (by omega)
  by_cases h9 : n < 50945
  · exact chkOddR_spec _ _ _ chkOddR_45945 n (by omega) (by omega) (by omega)
  by_cases h10 : n < 55945
  · exact chkOddR_spec _ _ _ chkOddR_50945 n (by omega) (by omega) (by omega)
  by_cases h11 : n < 60945
  · exact chkOddR_spec _ _ _ chkOddR_55945 n (by omega) (by omega) (by omega)
  by_cases h12 : n < 65945
  · exact chkOddR_spec _ _ _ chkOddR_60945 n (by omega) (by omega) (by omega)
  by_cases h13 : n < 70945
  · exact chkOddR_spec _ _ _ chkOddR_65945 n (by omega) (by omega) (by omega)
  by_cases h14 : n < 75945
  · exact chkOddR_spec _ _ _ chkOddR_70945 n (by omega) (by omega) (by omega)
  by_cases h15 : n < 80945
  · exact chkOddR_spec _ _ _ chkOddR_75945 n (by omega) (by omega) (by omega)
  by_cases h16 : n < 85945
  · exact chkOddR_spec _ _ _ chkOddR_80945 n (by omega) (by omega) (by omega)
  by_cases h17 : n < 90945
  · exact chkOddR_spec _ _ _ chkOddR_85945 n (by omega) (by omega) (by omega)
  by_cases h18 : n < 95945
  · exact chkOddR_spec _ _ _ chkOddR_90945 n (by omega) (by omega) (by omega)
  exact chkOddR_spec _ _ _ chkOddR_95945 n (by omega) (by omega) (by omega)

/-- **Every odd covering (distinct odd moduli `> 1`) has lcm greater than 100000.** -/
theorem odd_covering_lcm_gt_100000 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    100000 < S.lcmModuli := by
  have h945 := odd_covering_lcm_ge_945 S hS hA hO
  have hodd := Nat.odd_iff.mp (S.odd_lcmModuli hO)
  by_contra hle
  push Not at hle
  have hlt : S.lcmModuli < 100000 := by
    rcases hle.lt_or_eq with h | h
    · exact h
    · rw [h] at hodd; norm_num at hodd
  obtain ⟨k, hk⟩ := okN_of_odd_lt _ h945 (by omega) hodd
  exact not_covers_of_okN S hS hA _ k rfl hodd hk

end Erdos7
