import Erdos7.BFF1Range
import Erdos7.ZBound

/-!
# Every odd covering has lcm `≥ 6,891,885` (Brief 116)

`bffRange 6891885` is checked by the kernel (`decide +kernel`, under a second of kernel time; 698 calls of `go`,
counted by `scripts/e7_bff1range.py`), so every odd `n < 6,891,885` has `ψ(n) < 1` and by BFF I (`bff1`,
Berger–Felzenbaum–Fraenkel 1986) is not the lcm of a covering with distinct moduli `> 1`. This is BFF I's frontier:
`6,891,885 = 3⁴·5·7·11·13·17` has `ψ ≥ 1` (`bffRange 6891887 = false`, computed). It supersedes
`odd_covering_lcm_gt_100000` (Brief 104). The known uncertified frontier (BFF 1987, condition II) is 218,243,025.
-/

namespace Erdos7

/-- The range `[1, 10⁶)`, the first measurement (kernel time well under a second). -/
theorem bffRange_1000000 : bffRange 1000000 = true := by decide +kernel

theorem bffRange_6891885 : bffRange 6891885 = true := by decide +kernel

/-- **Every covering with distinct odd moduli `> 1` has lcm at least 6,891,885** (BFF I's frontier, certified). -/
theorem odd_covering_lcm_ge_6891885 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    6891885 ≤ S.lcmModuli :=
  odd_covering_lcm_ge_of_bffRange bffRange_6891885 S hS hA hO

/-- Consistency with Brief 104. -/
theorem odd_covering_lcm_gt_100000' (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    100000 < S.lcmModuli := by
  have := odd_covering_lcm_ge_6891885 S hS hA hO
  omega

end Erdos7
