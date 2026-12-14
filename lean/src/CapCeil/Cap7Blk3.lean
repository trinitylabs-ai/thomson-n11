import CapCeil.Cap7Data3

/-! # w7: block rows equal the semantic part rows, part 3 (native_decide; emit7.py) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk11 : blockOK sc.mom sc.supp W b11.cols b11.rows b11.n s11 = true := by native_decide

end Thomson.Cap7
