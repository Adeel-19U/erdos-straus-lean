import Erdos7.SlabLeafList
import Erdos7.BFF2RangeCert

/-!
# Every odd covering has lcm `≥ 3,797,428,635` (Briefs 140 and 144)

`slabRange slabLeaves N` is checked by the kernel: Brief 123's search (`go2`) with the extra leaf test of
`go3`. To 4,583,103,525 the mirror (`scripts/e7_slabrange_gen.py`) counts 29,130 calls, 4,232 leaves closed by BFF II (`gCheck`) and
120 leaves closed by Theorem B; those 120 are in `slabLeaves`, each certified in `SlabLeaves*.lean` with Brief 127's
rule set (106 with BFF's own enlargement, 5 with the template `T`, 9 with explicit rule lists). 113 leaves have at
most 7 primes and use `slabCheck` (Brief 129); the 7 with 8 primes (the first is
`1,673,196,525 = 3²·5²·7·11·13·17·19·23`, where Brief 140 stopped) use `slabCheck2` (`SlabCert2.lean`, Brief 144),
which tabulates `ū` once per sub-list of the primes.

The leaves are certified for the whole of Brief 127's range (to 4,583,103,525), but the range search itself is
checked here only to 3,797,428,635: `slabRange slabLeaves 3797428635` takes about 45 s and 5.7 GB in one kernel
call, and `slabRange slabLeaves 4583103525` (29,130 calls) runs out of memory on 8 GB. Reaching 4,583,103,525 needs
the search split into a few separately checked subtrees (Brief 144 report). Erdős Problem 7 remains open.
-/

namespace Erdos7

theorem slabRange_3797428635 : slabRange slabLeaves 3797428635 = true := by decide +kernel

/-- **Every covering with distinct odd moduli `> 1` has lcm at least 3,797,428,635** (BFF I, BFF II and Theorem B,
certified). -/
theorem odd_covering_lcm_ge_3797428635 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    3797428635 ≤ S.lcmModuli :=
  odd_covering_lcm_ge_of_slabRange slabGood_slabLeaves slabRange_3797428635 S hS hA hO

/-- Brief 140's headline, kept as a corollary. -/
theorem odd_covering_lcm_ge_1673196525 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    1673196525 ≤ S.lcmModuli := by
  have := odd_covering_lcm_ge_3797428635 S hS hA hO
  omega

/-- Consistency with Brief 129. -/
theorem odd_covering_lcm_ge_218243027' (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    218243027 ≤ S.lcmModuli := by
  have := odd_covering_lcm_ge_3797428635 S hS hA hO
  omega

end Erdos7
