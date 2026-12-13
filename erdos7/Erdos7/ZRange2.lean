import Erdos7.ZRange1

/-! Kernel checks for `odd_covering_lcm_gt_100000` (Brief 104), part 2 of 4: `okN` on blocks of up to 2500 odd
numbers. The files are chained so that they are checked one after another (memory). -/

namespace Erdos7

theorem chkOddR_25945 : chkOddR 25945 81 2500 = true := by decide +kernel

theorem chkOddR_30945 : chkOddR 30945 88 2500 = true := by decide +kernel

theorem chkOddR_35945 : chkOddR 35945 95 2500 = true := by decide +kernel

theorem chkOddR_40945 : chkOddR 40945 101 2500 = true := by decide +kernel

theorem chkOddR_45945 : chkOddR 45945 107 2500 = true := by decide +kernel

end Erdos7
