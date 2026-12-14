import Deg78.D7_4

namespace Thomson.Exact7S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.StarInst7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk37_ok : blockOK sc.mom sc.supp W b37.cols b37.rows b37.n sp37 = true := by decide +kernel
theorem blk38_ok : blockOK sc.mom sc.supp W b38.cols b38.rows b38.n sp38 = true := by decide +kernel

end Thomson.Exact7S
