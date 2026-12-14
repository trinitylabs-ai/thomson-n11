import CapCeil.Cap7Data4

/-! # w7: block rows equal the semantic part rows, part 4 (native_decide; emit7.py) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk12 : blockOK sc.mom sc.supp W b12.cols b12.rows b12.n s12 = true := by native_decide

end Thomson.Cap7
