import Erdos7.ZRange3

/-! Kernel checks for `odd_covering_lcm_gt_100000` (Brief 104), part 4 of 4: `okN` on blocks of up to 2500 odd
numbers. The files are chained so that they are checked one after another (memory). -/

namespace Erdos7

theorem chkOddR_75945 : chkOddR 75945 138 2500 = true := by decide +kernel

theorem chkOddR_80945 : chkOddR 80945 142 2500 = true := by decide +kernel

theorem chkOddR_85945 : chkOddR 85945 147 2500 = true := by decide +kernel

theorem chkOddR_90945 : chkOddR 90945 151 2500 = true := by decide +kernel

theorem chkOddR_95945 : chkOddR 95945 155 2028 = true := by decide +kernel

end Erdos7
