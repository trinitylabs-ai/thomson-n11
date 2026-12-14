import CapCeil.Cap7Data5

/-! # w7: block rows equal the semantic part rows, part 5 (native_decide; emit7.py) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk13 : blockOK sc.mom sc.supp W b13.cols b13.rows b13.n s13 = true := by native_decide
theorem blk14 : blockOK sc.mom sc.supp W b14.cols b14.rows b14.n s14 = true := by native_decide
theorem blk15 : blockOK sc.mom sc.supp W b15.cols b15.rows b15.n s15 = true := by native_decide
theorem blk16 : blockOK sc.mom sc.supp W b16.cols b16.rows b16.n s16 = true := by native_decide
theorem blk17 : blockOK sc.mom sc.supp W b17.cols b17.rows b17.n s17 = true := by native_decide
theorem blk18 : blockOK sc.mom sc.supp W b18.cols b18.rows b18.n s18 = true := by native_decide

end Thomson.Cap7
