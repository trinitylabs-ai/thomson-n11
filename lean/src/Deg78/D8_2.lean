import Deg78.D8_1

namespace Thomson.Exact8S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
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

end Thomson.Exact8S
