import Deg78.D7_5

namespace Thomson.Exact7S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.StarInst7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk39_ok : blockOK sc.mom sc.supp W b39.cols b39.rows b39.n sp39 = true := by decide +kernel
theorem blk40_ok : blockOK sc.mom sc.supp W b40.cols b40.rows b40.n sp40 = true := by decide +kernel
theorem blk41_ok : blockOK sc.mom sc.supp W b41.cols b41.rows b41.n sp41 = true := by decide +kernel
theorem blk42_ok : blockOK sc.mom sc.supp W b42.cols b42.rows b42.n sp42 = true := by decide +kernel
theorem blk43_ok : blockOK sc.mom sc.supp W b43.cols b43.rows b43.n sp43 = true := by decide +kernel
theorem blk44_ok : blockOK sc.mom sc.supp W b44.cols b44.rows b44.n sp44 = true := by decide +kernel
theorem blk45_ok : blockOK sc.mom sc.supp W b45.cols b45.rows b45.n sp45 = true := by decide +kernel
theorem blk46_ok : blockOK sc.mom sc.supp W b46.cols b46.rows b46.n sp46 = true := by decide +kernel
theorem blk47_ok : blockOK sc.mom sc.supp W b47.cols b47.rows b47.n sp47 = true := by decide +kernel

end Thomson.Exact7S
