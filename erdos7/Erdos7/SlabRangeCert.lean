import Erdos7.SlabLeafList
import Erdos7.SlabRangeP5
import Erdos7.BFF2RangeCert

/-!
# Every odd covering has lcm `≥ 4,583,103,525` (Briefs 140, 144 and 150)

`slabRange slabLeaves N` is Brief 123's search (`go2`) with the extra leaf test of `go3`. To 4,583,103,525 the mirror
(`scripts/e7_slabrange_gen.py`) counts 29,130 calls, 4,232 leaves closed by BFF II (`gCheck`) and 120 leaves closed by
Theorem B; those 120 are in `slabLeaves`, each certified in `SlabLeaves*.lean` with Brief 127's rule set (106 with
BFF's own enlargement, 5 with the template `T`, 9 with explicit rule lists). 113 leaves have at most 7 primes and use
`slabCheck` (Brief 129); the 7 with 8 primes use `slabCheck2` (`SlabCert2.lean`, Brief 144).

One `decide +kernel` call for the whole search runs out of memory on 8 GB (Brief 144), so Brief 150 cuts the tree
(`scripts/e7_slabsplit_gen.py`): the root's chain over powers of 3 is unfolded by hand with `go3_step`
(`SlabRangeSplit.lean`) for 3, 9, 27 and 81, the child at 27 (`m = 27`) is unfolded once more at the prime 5, and the
six subtrees left are checked in `SlabRangeP1..P5.lean`, one `decide +kernel` theorem each (at most 6,957 calls, peak
about 5 GB, under a minute each). Erdős Problem 7 remains open.
-/

namespace Erdos7

theorem slabGlue_5 : go3 slabLeaves 4583103522 4583103525 [] 1 1 0 1 3 4 81 = true :=
  go3_step (f := 4583103521) (by decide) (by decide) (by decide +kernel) slabPiece_5 slabPiece_6

theorem slabGlue_4 : go3 slabLeaves 4583103522 4583103525 [(3, 3)] 28 54 26 27 5 1 5 = true :=
  go3_step (f := 4583103521) (by decide) (by decide) (by decide +kernel) slabPiece_3 slabPiece_4

theorem slabGlue_3 : go3 slabLeaves 4583103523 4583103525 [] 1 1 0 1 3 3 27 = true :=
  go3_step (f := 4583103522) (by decide) (by decide) (by decide +kernel) slabGlue_4 slabGlue_5

theorem slabGlue_2 : go3 slabLeaves 4583103524 4583103525 [] 1 1 0 1 3 2 9 = true :=
  go3_step (f := 4583103523) (by decide) (by decide) (by decide +kernel) slabPiece_2 slabGlue_3

theorem slabGlue_1 : go3 slabLeaves 4583103525 4583103525 [] 1 1 0 1 3 1 3 = true :=
  go3_step (f := 4583103524) (by decide) (by decide) (by decide +kernel) slabPiece_1 slabGlue_2

theorem slabRange_4583103525 : slabRange slabLeaves 4583103525 = true := slabGlue_1

/-- **Every covering with distinct odd moduli `> 1` has lcm at least 4,583,103,525** (BFF I, BFF II and Theorem B,
certified; the search split into pieces, Brief 150). -/
theorem odd_covering_lcm_ge_4583103525 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    4583103525 ≤ S.lcmModuli :=
  odd_covering_lcm_ge_of_slabRange slabGood_slabLeaves slabRange_4583103525 S hS hA hO

/-- Brief 144's headline, kept as a corollary. -/
theorem odd_covering_lcm_ge_3797428635 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    3797428635 ≤ S.lcmModuli := by
  have := odd_covering_lcm_ge_4583103525 S hS hA hO
  omega

/-- Brief 140's headline, kept as a corollary. -/
theorem odd_covering_lcm_ge_1673196525 (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    1673196525 ≤ S.lcmModuli := by
  have := odd_covering_lcm_ge_4583103525 S hS hA hO
  omega

/-- Consistency with Brief 129. -/
theorem odd_covering_lcm_ge_218243027' (S : CongSys) (hS : S.Covers) (hA : S.Admissible) (hO : S.OddModuli) :
    218243027 ≤ S.lcmModuli := by
  have := odd_covering_lcm_ge_4583103525 S hS hA hO
  omega

end Erdos7
