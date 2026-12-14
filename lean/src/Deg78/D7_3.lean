import Deg78.D7_2

namespace Thomson.Exact7S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.StarInst7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk15_ok : blockOK sc.mom sc.supp W b15.cols b15.rows b15.n sp15 = true := by decide +kernel
theorem blk16_ok : blockOK sc.mom sc.supp W b16.cols b16.rows b16.n sp16 = true := by decide +kernel
theorem blk17_ok : blockOK sc.mom sc.supp W b17.cols b17.rows b17.n sp17 = true := by decide +kernel
theorem blk18_ok : blockOK sc.mom sc.supp W b18.cols b18.rows b18.n sp18 = true := by decide +kernel
theorem blk19_ok : blockOK sc.mom sc.supp W b19.cols b19.rows b19.n sp19 = true := by decide +kernel
theorem blk20_ok : blockOK sc.mom sc.supp W b20.cols b20.rows b20.n sp20 = true := by decide +kernel
theorem blk21_ok : blockOK sc.mom sc.supp W b21.cols b21.rows b21.n sp21 = true := by decide +kernel
theorem blk22_ok : blockOK sc.mom sc.supp W b22.cols b22.rows b22.n sp22 = true := by decide +kernel
theorem blk23_ok : blockOK sc.mom sc.supp W b23.cols b23.rows b23.n sp23 = true := by decide +kernel
theorem blk24_ok : blockOK sc.mom sc.supp W b24.cols b24.rows b24.n sp24 = true := by decide +kernel
theorem blk25_ok : blockOK sc.mom sc.supp W b25.cols b25.rows b25.n sp25 = true := by decide +kernel
theorem blk26_ok : blockOK sc.mom sc.supp W b26.cols b26.rows b26.n sp26 = true := by decide +kernel
theorem blk27_ok : blockOK sc.mom sc.supp W b27.cols b27.rows b27.n sp27 = true := by decide +kernel
theorem blk28_ok : blockOK sc.mom sc.supp W b28.cols b28.rows b28.n sp28 = true := by decide +kernel

end Thomson.Exact7S
