import Deg78.D7_6

namespace Thomson.Exact7S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.StarInst7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk48_ok : blockOK sc.mom sc.supp W b48.cols b48.rows b48.n sp48 = true := by decide +kernel
theorem blk49_ok : blockOK sc.mom sc.supp W b49.cols b49.rows b49.n sp49 = true := by decide +kernel
theorem blk50_ok : blockOK sc.mom sc.supp W b50.cols b50.rows b50.n sp50 = true := by decide +kernel
theorem blk51_ok : blockOK sc.mom sc.supp W b51.cols b51.rows b51.n sp51 = true := by decide +kernel
theorem blk52_ok : blockOK sc.mom sc.supp W b52.cols b52.rows b52.n sp52 = true := by decide +kernel
theorem blk53_ok : blockOK sc.mom sc.supp W b53.cols b53.rows b53.n sp53 = true := by decide +kernel
theorem blk54_ok : blockOK sc.mom sc.supp W b54.cols b54.rows b54.n sp54 = true := by decide +kernel
theorem blk55_ok : blockOK sc.mom sc.supp W b55.cols b55.rows b55.n sp55 = true := by decide +kernel
theorem blk56_ok : blockOK sc.mom sc.supp W b56.cols b56.rows b56.n sp56 = true := by decide +kernel
theorem blk57_ok : blockOK sc.mom sc.supp W b57.cols b57.rows b57.n sp57 = true := by decide +kernel
theorem blk58_ok : blockOK sc.mom sc.supp W b58.cols b58.rows b58.n sp58 = true := by decide +kernel

end Thomson.Exact7S
