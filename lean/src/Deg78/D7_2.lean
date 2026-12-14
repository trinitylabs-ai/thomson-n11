import Deg78.D7_1

namespace Thomson.Exact7S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.StarInst7
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert_ok : check cert = true := by decide +kernel

theorem blk0_ok : blockOK sc.mom sc.supp W b0.cols b0.rows b0.n sp0 = true := by decide +kernel
theorem blk1_ok : blockOK sc.mom sc.supp W b1.cols b1.rows b1.n sp1 = true := by decide +kernel
theorem blk2_ok : blockOK sc.mom sc.supp W b2.cols b2.rows b2.n sp2 = true := by decide +kernel
theorem blk3_ok : blockOK sc.mom sc.supp W b3.cols b3.rows b3.n sp3 = true := by decide +kernel
theorem blk4_ok : blockOK sc.mom sc.supp W b4.cols b4.rows b4.n sp4 = true := by decide +kernel
theorem blk5_ok : blockOK sc.mom sc.supp W b5.cols b5.rows b5.n sp5 = true := by decide +kernel
theorem blk6_ok : blockOK sc.mom sc.supp W b6.cols b6.rows b6.n sp6 = true := by decide +kernel
theorem blk7_ok : blockOK sc.mom sc.supp W b7.cols b7.rows b7.n sp7 = true := by decide +kernel
theorem blk8_ok : blockOK sc.mom sc.supp W b8.cols b8.rows b8.n sp8 = true := by decide +kernel
theorem blk9_ok : blockOK sc.mom sc.supp W b9.cols b9.rows b9.n sp9 = true := by decide +kernel
theorem blk10_ok : blockOK sc.mom sc.supp W b10.cols b10.rows b10.n sp10 = true := by decide +kernel
theorem blk11_ok : blockOK sc.mom sc.supp W b11.cols b11.rows b11.n sp11 = true := by decide +kernel
theorem blk12_ok : blockOK sc.mom sc.supp W b12.cols b12.rows b12.n sp12 = true := by decide +kernel
theorem blk13_ok : blockOK sc.mom sc.supp W b13.cols b13.rows b13.n sp13 = true := by decide +kernel
theorem blk14_ok : blockOK sc.mom sc.supp W b14.cols b14.rows b14.n sp14 = true := by decide +kernel

end Thomson.Exact7S
