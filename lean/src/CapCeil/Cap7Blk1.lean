import CapCeil.Cap7Data1

/-! # w7: block rows equal the semantic part rows, part 1 (native_decide; emit7.py) -/

namespace Thomson.Cap7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk0 : blockOK sc.mom sc.supp W b0.cols b0.rows b0.n s0 = true := by native_decide
theorem blk1 : blockOK sc.mom sc.supp W b1.cols b1.rows b1.n s1 = true := by native_decide
theorem blk2 : blockOK sc.mom sc.supp W b2.cols b2.rows b2.n s2 = true := by native_decide
theorem blk3 : blockOK sc.mom sc.supp W b3.cols b3.rows b3.n s3 = true := by native_decide
theorem blk4 : blockOK sc.mom sc.supp W b4.cols b4.rows b4.n s4 = true := by native_decide
theorem blk5 : blockOK sc.mom sc.supp W b5.cols b5.rows b5.n s5 = true := by native_decide
theorem blk6 : blockOK sc.mom sc.supp W b6.cols b6.rows b6.n s6 = true := by native_decide
theorem blk7 : blockOK sc.mom sc.supp W b7.cols b7.rows b7.n s7 = true := by native_decide
theorem blk8 : blockOK sc.mom sc.supp W b8.cols b8.rows b8.n s8 = true := by native_decide
theorem blk9 : blockOK sc.mom sc.supp W b9.cols b9.rows b9.n s9 = true := by native_decide

end Thomson.Cap7
