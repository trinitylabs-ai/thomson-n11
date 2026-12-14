import CapCeil.Cap7Data2

/-! # w7: block rows equal the semantic part rows, part 2 (native_decide; emit7.py) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk10 : blockOK sc.mom sc.supp W b10.cols b10.rows b10.n s10 = true := by native_decide

end Thomson.Cap7
