import CapCeil.CapW7Chk

/-! # w7: pure-kernel blockOK projections part 2 -/

namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk24 : blockOK (mom3 sc nt) (supp3 sc nt) W b24.cols b24.rows b24.n s24 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 24 b24 b24L 50 s24 rfl (by decide) rfl
theorem blk25 : blockOK (mom3 sc nt) (supp3 sc nt) W b25.cols b25.rows b25.n s25 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 25 b25 b25L 34 s25 rfl (by decide) rfl
theorem blk26 : blockOK (mom3 sc nt) (supp3 sc nt) W b26.cols b26.rows b26.n s26 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 26 b26 b26L 22 s26 rfl (by decide) rfl
theorem blk27 : blockOK (mom3 sc nt) (supp3 sc nt) W b27.cols b27.rows b27.n s27 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 27 b27 b27L 13 s27 rfl (by decide) rfl
theorem blk28 : blockOK (mom3 sc nt) (supp3 sc nt) W b28.cols b28.rows b28.n s28 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 28 b28 b28L 34 s28 rfl (by decide) rfl
theorem blk29 : blockOK (mom3 sc nt) (supp3 sc nt) W b29.cols b29.rows b29.n s29 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 29 b29 b29L 22 s29 rfl (by decide) rfl
theorem blk30 : blockOK (mom3 sc nt) (supp3 sc nt) W b30.cols b30.rows b30.n s30 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 30 b30 b30L 34 s30 rfl (by decide) rfl
theorem blk31 : blockOK (mom3 sc nt) (supp3 sc nt) W b31.cols b31.rows b31.n s31 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 31 b31 b31L 22 s31 rfl (by decide) rfl
theorem blk32 : blockOK (mom3 sc nt) (supp3 sc nt) W b32.cols b32.rows b32.n s32 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 32 b32 b32L 34 s32 rfl (by decide) rfl

end Thomson.CapW7
