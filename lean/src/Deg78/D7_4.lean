import Deg78.D7_3

namespace Thomson.Exact7S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.StarInst7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk29_ok : blockOK sc.mom sc.supp W b29.cols b29.rows b29.n sp29 = true := by decide +kernel
theorem blk30_ok : blockOK sc.mom sc.supp W b30.cols b30.rows b30.n sp30 = true := by decide +kernel
theorem blk31_ok : blockOK sc.mom sc.supp W b31.cols b31.rows b31.n sp31 = true := by decide +kernel
theorem blk32_ok : blockOK sc.mom sc.supp W b32.cols b32.rows b32.n sp32 = true := by decide +kernel
theorem blk33_ok : blockOK sc.mom sc.supp W b33.cols b33.rows b33.n sp33 = true := by decide +kernel
theorem blk34_ok : blockOK sc.mom sc.supp W b34.cols b34.rows b34.n sp34 = true := by decide +kernel
theorem blk35_ok : blockOK sc.mom sc.supp W b35.cols b35.rows b35.n sp35 = true := by decide +kernel
theorem blk36_ok : blockOK sc.mom sc.supp W b36.cols b36.rows b36.n sp36 = true := by decide +kernel

end Thomson.Exact7S
