import CapCeil.CapW0Chk

/-! # w0: pure-kernel blockOK projections part 2 -/

namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk29 : blockOK (mom3 sc nt) (supp3 sc nt) W b29.cols b29.rows b29.n s29 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 29 b29 b29L 28 s29 rfl (by decide) rfl
theorem blk30 : blockOK (mom3 sc nt) (supp3 sc nt) W b30.cols b30.rows b30.n s30 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 30 b30 b30L 42 s30 rfl (by decide) rfl
theorem blk31 : blockOK (mom3 sc nt) (supp3 sc nt) W b31.cols b31.rows b31.n s31 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 31 b31 b31L 28 s31 rfl (by decide) rfl
theorem blk32 : blockOK (mom3 sc nt) (supp3 sc nt) W b32.cols b32.rows b32.n s32 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 32 b32 b32L 42 s32 rfl (by decide) rfl
theorem blk33 : blockOK (mom3 sc nt) (supp3 sc nt) W b33.cols b33.rows b33.n s33 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 33 b33 b33L 28 s33 rfl (by decide) rfl
theorem blk34 : blockOK (mom3 sc nt) (supp3 sc nt) W b34.cols b34.rows b34.n s34 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 34 b34 b34L 56 s34 rfl (by decide) rfl
theorem blk35 : blockOK (mom3 sc nt) (supp3 sc nt) W b35.cols b35.rows b35.n s35 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 35 b35 b35L 56 s35 rfl (by decide) rfl
theorem blk36 : blockOK (mom3 sc nt) (supp3 sc nt) W b36.cols b36.rows b36.n s36 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 36 b36 b36L 6 s36 rfl (by decide) rfl
theorem blk37 : blockOK (mom3 sc nt) (supp3 sc nt) W b37.cols b37.rows b37.n s37 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 37 b37 b37L 16 s37 rfl (by decide) rfl
theorem blk38 : blockOK (mom3 sc nt) (supp3 sc nt) W b38.cols b38.rows b38.n s38 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 38 b38 b38L 14 s38 rfl (by decide) rfl
theorem blk39 : blockOK (mom3 sc nt) (supp3 sc nt) W b39.cols b39.rows b39.n s39 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 39 b39 b39L 12 s39 rfl (by decide) rfl
theorem blk40 : blockOK (mom3 sc nt) (supp3 sc nt) W b40.cols b40.rows b40.n s40 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 40 b40 b40L 10 s40 rfl (by decide) rfl
theorem blk41 : blockOK (mom3 sc nt) (supp3 sc nt) W b41.cols b41.rows b41.n s41 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 41 b41 b41L 8 s41 rfl (by decide) rfl
theorem blk42 : blockOK (mom3 sc nt) (supp3 sc nt) W b42.cols b42.rows b42.n s42 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 42 b42 b42L 6 s42 rfl (by decide) rfl
theorem blk43 : blockOK (mom3 sc nt) (supp3 sc nt) W b43.cols b43.rows b43.n s43 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 43 b43 b43L 4 s43 rfl (by decide) rfl
theorem blk44 : blockOK (mom3 sc nt) (supp3 sc nt) W b44.cols b44.rows b44.n s44 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 44 b44 b44L 2 s44 rfl (by decide) rfl
theorem blk45 : blockOK (mom3 sc nt) (supp3 sc nt) W b45.cols b45.rows b45.n s45 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 45 b45 b45L 3 s45 rfl (by decide) rfl
theorem blk46 : blockOK (mom3 sc nt) (supp3 sc nt) W b46.cols b46.rows b46.n s46 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 46 b46 b46L 3 s46 rfl (by decide) rfl
theorem blk47 : blockOK (mom3 sc nt) (supp3 sc nt) W b47.cols b47.rows b47.n s47 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 47 b47 b47L 3 s47 rfl (by decide) rfl
theorem blk48 : blockOK (mom3 sc nt) (supp3 sc nt) W b48.cols b48.rows b48.n s48 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 48 b48 b48L 3 s48 rfl (by decide) rfl
theorem blk49 : blockOK (mom3 sc nt) (supp3 sc nt) W b49.cols b49.rows b49.n s49 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 49 b49 b49L 3 s49 rfl (by decide) rfl
theorem blk50 : blockOK (mom3 sc nt) (supp3 sc nt) W b50.cols b50.rows b50.n s50 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 50 b50 b50L 3 s50 rfl (by decide) rfl
theorem blk51 : blockOK (mom3 sc nt) (supp3 sc nt) W b51.cols b51.rows b51.n s51 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 51 b51 b51L 3 s51 rfl (by decide) rfl
theorem blk52 : blockOK (mom3 sc nt) (supp3 sc nt) W b52.cols b52.rows b52.n s52 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 52 b52 b52L 3 s52 rfl (by decide) rfl
theorem blk53 : blockOK (mom3 sc nt) (supp3 sc nt) W b53.cols b53.rows b53.n s53 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 53 b53 b53L 3 s53 rfl (by decide) rfl
theorem blk54 : blockOK (mom3 sc nt) (supp3 sc nt) W b54.cols b54.rows b54.n s54 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 54 b54 b54L 3 s54 rfl (by decide) rfl
theorem blk55 : blockOK (mom3 sc nt) (supp3 sc nt) W b55.cols b55.rows b55.n s55 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 55 b55 b55L 3 s55 rfl (by decide) rfl
theorem blk56 : blockOK (mom3 sc nt) (supp3 sc nt) W b56.cols b56.rows b56.n s56 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 56 b56 b56L 56 s56 rfl (by decide) rfl
theorem blk57 : blockOK (mom3 sc nt) (supp3 sc nt) W b57.cols b57.rows b57.n s57 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 57 b57 b57L 20 s57 rfl (by decide) rfl
theorem blk58 : blockOK (mom3 sc nt) (supp3 sc nt) W b58.cols b58.rows b58.n s58 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 58 b58 b58L 35 s58 rfl (by decide) rfl

end Thomson.CapW0
