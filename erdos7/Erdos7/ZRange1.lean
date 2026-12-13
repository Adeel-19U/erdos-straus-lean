import Erdos7.ZCert

/-! Kernel checks for `odd_covering_lcm_gt_100000` (Brief 104), part 1 of 4: `okN` on blocks of up to 2500 odd
numbers. The files are chained so that they are checked one after another (memory). -/

namespace Erdos7

theorem chkOddR_945 : chkOddR 945 15 2500 = true := by decide +kernel

theorem chkOddR_5945 : chkOddR 5945 39 2500 = true := by decide +kernel

theorem chkOddR_10945 : chkOddR 10945 52 2500 = true := by decide +kernel

theorem chkOddR_15945 : chkOddR 15945 63 2500 = true := by decide +kernel

theorem chkOddR_20945 : chkOddR 20945 72 2500 = true := by decide +kernel

end Erdos7
