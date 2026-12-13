import Erdos7.ZRange2

/-! Kernel checks for `odd_covering_lcm_gt_100000` (Brief 104), part 3 of 4: `okN` on blocks of up to 2500 odd
numbers. The files are chained so that they are checked one after another (memory). -/

namespace Erdos7

theorem chkOddR_50945 : chkOddR 50945 113 2500 = true := by decide +kernel

theorem chkOddR_55945 : chkOddR 55945 118 2500 = true := by decide +kernel

theorem chkOddR_60945 : chkOddR 60945 123 2500 = true := by decide +kernel

theorem chkOddR_65945 : chkOddR 65945 128 2500 = true := by decide +kernel

theorem chkOddR_70945 : chkOddR 70945 133 2500 = true := by decide +kernel

end Erdos7
