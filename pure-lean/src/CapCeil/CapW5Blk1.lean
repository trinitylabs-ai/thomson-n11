import CapCeil.CapW5Chk

/-! # w5: pure-kernel blockOK projections part 1 -/

namespace Thomson.CapW5
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk0 : blockOK (mom3 sc nt) (supp3 sc nt) W b0.cols b0.rows b0.n s0 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 0 b0 b0L 13 s0 rfl (by decide) rfl
theorem blk1 : blockOK (mom3 sc nt) (supp3 sc nt) W b1.cols b1.rows b1.n s1 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 1 b1 b1L 13 s1 rfl (by decide) rfl
theorem blk2 : blockOK (mom3 sc nt) (supp3 sc nt) W b2.cols b2.rows b2.n s2 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 2 b2 b2L 13 s2 rfl (by decide) rfl
theorem blk3 : blockOK (mom3 sc nt) (supp3 sc nt) W b3.cols b3.rows b3.n s3 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 3 b3 b3L 13 s3 rfl (by decide) rfl
theorem blk4 : blockOK (mom3 sc nt) (supp3 sc nt) W b4.cols b4.rows b4.n s4 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 4 b4 b4L 13 s4 rfl (by decide) rfl
theorem blk5 : blockOK (mom3 sc nt) (supp3 sc nt) W b5.cols b5.rows b5.n s5 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 5 b5 b5L 13 s5 rfl (by decide) rfl
theorem blk6 : blockOK (mom3 sc nt) (supp3 sc nt) W b6.cols b6.rows b6.n s6 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 6 b6 b6L 13 s6 rfl (by decide) rfl
theorem blk7 : blockOK (mom3 sc nt) (supp3 sc nt) W b7.cols b7.rows b7.n s7 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 7 b7 b7L 13 s7 rfl (by decide) rfl
theorem blk8 : blockOK (mom3 sc nt) (supp3 sc nt) W b8.cols b8.rows b8.n s8 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 8 b8 b8L 13 s8 rfl (by decide) rfl
theorem blk9 : blockOK (mom3 sc nt) (supp3 sc nt) W b9.cols b9.rows b9.n s9 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 9 b9 b9L 13 s9 rfl (by decide) rfl
theorem blk10 : blockOK (mom3 sc nt) (supp3 sc nt) W b10.cols b10.rows b10.n s10 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 10 b10 b10L 7 s10 rfl (by decide) rfl
theorem blk11 : blockOK (mom3 sc nt) (supp3 sc nt) W b11.cols b11.rows b11.n s11 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 11 b11 b11L 5 s11 rfl (by decide) rfl
theorem blk12 : blockOK (mom3 sc nt) (supp3 sc nt) W b12.cols b12.rows b12.n s12 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 12 b12 b12L 6 s12 rfl (by decide) rfl
theorem blk13 : blockOK (mom3 sc nt) (supp3 sc nt) W b13.cols b13.rows b13.n s13 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 13 b13 b13L 6 s13 rfl (by decide) rfl
theorem blk14 : blockOK (mom3 sc nt) (supp3 sc nt) W b14.cols b14.rows b14.n s14 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 14 b14 b14L 28 s14 rfl (by decide) rfl
theorem blk15 : blockOK (mom3 sc nt) (supp3 sc nt) W b15.cols b15.rows b15.n s15 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 15 b15 b15L 15 s15 rfl (by decide) rfl
theorem blk16 : blockOK (mom3 sc nt) (supp3 sc nt) W b16.cols b16.rows b16.n s16 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 16 b16 b16L 21 s16 rfl (by decide) rfl
theorem blk17 : blockOK (mom3 sc nt) (supp3 sc nt) W b17.cols b17.rows b17.n s17 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 17 b17 b17L 21 s17 rfl (by decide) rfl
theorem blk18 : blockOK (mom3 sc nt) (supp3 sc nt) W b18.cols b18.rows b18.n s18 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 18 b18 b18L 21 s18 rfl (by decide) rfl
theorem blk19 : blockOK (mom3 sc nt) (supp3 sc nt) W b19.cols b19.rows b19.n s19 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 19 b19 b19L 21 s19 rfl (by decide) rfl
theorem blk20 : blockOK (mom3 sc nt) (supp3 sc nt) W b20.cols b20.rows b20.n s20 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 20 b20 b20L 21 s20 rfl (by decide) rfl
theorem blk21 : blockOK (mom3 sc nt) (supp3 sc nt) W b21.cols b21.rows b21.n s21 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 21 b21 b21L 21 s21 rfl (by decide) rfl
theorem blk22 : blockOK (mom3 sc nt) (supp3 sc nt) W b22.cols b22.rows b22.n s22 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 22 b22 b22L 21 s22 rfl (by decide) rfl
theorem blk23 : blockOK (mom3 sc nt) (supp3 sc nt) W b23.cols b23.rows b23.n s23 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 23 b23 b23L 21 s23 rfl (by decide) rfl

end Thomson.CapW5
