import Erdos7.SlabLeafList
import Erdos7.BFF2RangeCert

/-!
# Every odd covering has lcm `≥ 1,673,196,525` (Brief 140)

`slabRange slabLeaves 1673196525` is checked by the kernel: Brief 123's search (`go2`) with the extra leaf test of
`go3`. The mirror (`scripts/e7_slabrange_gen.py`) counts 13,764 calls, 1,587 leaves closed by BFF II (`gCheck`) and
31 leaves closed by Theorem B; those 31 are in `slabLeaves`, each certified by `slabCheck` in `SlabLeaves*.lean`
with Brief 127's rule set (27 with BFF's own enlargement, 2 with the template `T`, 2 with explicit rule lists).

Why it stops at `1,673,196,525 = 3²·5²·7·11·13·17·19·23`: that is the first leaf with 8 primes, and `slabCheck`
runs out of memory there (the kernel's least-prime recursion `zP`; Brief 140 report). Brief 127's bound
4,583,103,525 needs 89 more leaves, 7 of them with 8 primes, so a leaner checker first. Erdős Problem 7 remains
open.
-/

namespace Erdos7

theorem slabRange_1673196525 : slabRange slabLeaves 1673196525 = true := by decide +kernel

/-- **Every covering with distinct odd moduli `> 1` has lcm at least 1,673,196,525** (BFF I, BFF II and Theorem B,
certified). -/
theorem odd_covering_lcm_ge_1673196525 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    1673196525 ≤ S.lcmModuli :=
  odd_covering_lcm_ge_of_slabRange slabGood_slabLeaves slabRange_1673196525 S hS hA hO

/-- Consistency with Brief 129. -/
theorem odd_covering_lcm_ge_218243027' (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    218243027 ≤ S.lcmModuli := by
  have := odd_covering_lcm_ge_1673196525 S hS hA hO
  omega

end Erdos7
