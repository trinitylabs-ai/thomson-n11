import CapCeil.CapW1Data

/-! # w1: blockOK checks part 2 (`native_decide`) -/

namespace Thomson.CapW1
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk24 : blockOK (mom3 sc nt) (supp3 sc nt) W b24.cols b24.rows b24.n s24 = true := by native_decide
theorem blk25 : blockOK (mom3 sc nt) (supp3 sc nt) W b25.cols b25.rows b25.n s25 = true := by native_decide
theorem blk26 : blockOK (mom3 sc nt) (supp3 sc nt) W b26.cols b26.rows b26.n s26 = true := by native_decide
theorem blk27 : blockOK (mom3 sc nt) (supp3 sc nt) W b27.cols b27.rows b27.n s27 = true := by native_decide
theorem blk28 : blockOK (mom3 sc nt) (supp3 sc nt) W b28.cols b28.rows b28.n s28 = true := by native_decide
theorem blk29 : blockOK (mom3 sc nt) (supp3 sc nt) W b29.cols b29.rows b29.n s29 = true := by native_decide
theorem blk30 : blockOK (mom3 sc nt) (supp3 sc nt) W b30.cols b30.rows b30.n s30 = true := by native_decide
theorem blk31 : blockOK (mom3 sc nt) (supp3 sc nt) W b31.cols b31.rows b31.n s31 = true := by native_decide

end Thomson.CapW1
