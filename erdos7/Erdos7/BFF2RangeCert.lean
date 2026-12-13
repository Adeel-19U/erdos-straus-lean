import Erdos7.BFF2Range
import Erdos7.BFF1RangeCert

/-!
# Every odd covering has lcm `≥ 218,243,025` (Brief 123)

`bff2Range 218243025` is checked by the kernel (`decide +kernel`, about 3 s of kernel time; 3,775 calls of `go2`,
204 leaves closed by `gCheck`, counted by `scripts/e7_bff2range.py`). So every odd `n < 218,243,025` is excluded by
Berger–Felzenbaum–Fraenkel's condition I (`bff1`, Acta Arith. 45 (1986)) or condition II (`bff2`, Acta Arith. 48
(1987)), and no covering with distinct odd moduli `> 1` has such an lcm. This is BFF's computed frontier
(`notes/e7/bff.md` §9, Briefs 103/105): `218,243,025 = 3³·5²·7·11·13·17·19` has `g = 175089/85085 ≈ 2.058 ≥ 2` for
the increasing labelling, and `bff2Range 218243027 = false` (checked by the kernel too, not stated here).
It supersedes `odd_covering_lcm_ge_6891885` (Brief 116, kept).
-/

namespace Erdos7

/-- The range `[1, 2·10⁷)`, the first measurement (kernel time about 0.3 s). -/
theorem bff2Range_20000000 : bff2Range 20000000 = true := by decide +kernel

theorem bff2Range_218243025 : bff2Range 218243025 = true := by decide +kernel

/-- **Every covering with distinct odd moduli `> 1` has lcm at least 218,243,025** (BFF I and II, certified). -/
theorem odd_covering_lcm_ge_218243025 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    218243025 ≤ S.lcmModuli :=
  odd_covering_lcm_ge_of_bff2Range bff2Range_218243025 S hS hA hO

/-- Consistency with Brief 116. -/
theorem odd_covering_lcm_ge_6891885' (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    6891885 ≤ S.lcmModuli := by
  have := odd_covering_lcm_ge_218243025 S hS hA hO
  omega

end Erdos7
