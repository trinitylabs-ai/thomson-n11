import CapCeil.CapW7Chk

/-! # w7: pure-kernel blockOK projections part 3 -/

namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem blk33 : blockOK (mom3 sc nt) (supp3 sc nt) W b33.cols b33.rows b33.n s33 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 33 b33 b33L 22 s33 rfl (by decide) rfl
theorem blk34 : blockOK (mom3 sc nt) (supp3 sc nt) W b34.cols b34.rows b34.n s34 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 34 b34 b34L 56 s34 rfl (by decide) rfl
theorem blk35 : blockOK (mom3 sc nt) (supp3 sc nt) W b35.cols b35.rows b35.n s35 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 35 b35 b35L 56 s35 rfl (by decide) rfl
theorem blk36 : blockOK (mom3 sc nt) (supp3 sc nt) W b36.cols b36.rows b36.n s36 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 36 b36 b36L 5 s36 rfl (by decide) rfl
theorem blk37 : blockOK (mom3 sc nt) (supp3 sc nt) W b37.cols b37.rows b37.n s37 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 37 b37 b37L 14 s37 rfl (by decide) rfl
theorem blk38 : blockOK (mom3 sc nt) (supp3 sc nt) W b38.cols b38.rows b38.n s38 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 38 b38 b38L 12 s38 rfl (by decide) rfl
theorem blk39 : blockOK (mom3 sc nt) (supp3 sc nt) W b39.cols b39.rows b39.n s39 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 39 b39 b39L 10 s39 rfl (by decide) rfl
theorem blk40 : blockOK (mom3 sc nt) (supp3 sc nt) W b40.cols b40.rows b40.n s40 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 40 b40 b40L 8 s40 rfl (by decide) rfl
theorem blk41 : blockOK (mom3 sc nt) (supp3 sc nt) W b41.cols b41.rows b41.n s41 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 41 b41 b41L 6 s41 rfl (by decide) rfl
theorem blk42 : blockOK (mom3 sc nt) (supp3 sc nt) W b42.cols b42.rows b42.n s42 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 42 b42 b42L 4 s42 rfl (by decide) rfl
theorem blk43 : blockOK (mom3 sc nt) (supp3 sc nt) W b43.cols b43.rows b43.n s43 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 43 b43 b43L 2 s43 rfl (by decide) rfl
theorem blk44 : blockOK (mom3 sc nt) (supp3 sc nt) W b44.cols b44.rows b44.n s44 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 44 b44 b44L 20 s44 rfl (by decide) rfl
theorem blk45 : blockOK (mom3 sc nt) (supp3 sc nt) W b45.cols b45.rows b45.n s45 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 45 b45 b45L 4 s45 rfl (by decide) rfl
theorem blk46 : blockOK (mom3 sc nt) (supp3 sc nt) W b46.cols b46.rows b46.n s46 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 46 b46 b46L 10 s46 rfl (by decide) rfl
theorem blk47 : blockOK (mom3 sc nt) (supp3 sc nt) W b47.cols b47.rows b47.n s47 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 47 b47 b47L 20 s47 rfl (by decide) rfl
theorem blk48 : blockOK (mom3 sc nt) (supp3 sc nt) W b48.cols b48.rows b48.n s48 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 48 b48 b48L 4 s48 rfl (by decide) rfl
theorem blk49 : blockOK (mom3 sc nt) (supp3 sc nt) W b49.cols b49.rows b49.n s49 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 49 b49 b49L 10 s49 rfl (by decide) rfl
theorem blk50 : blockOK (mom3 sc nt) (supp3 sc nt) W b50.cols b50.rows b50.n s50 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 50 b50 b50L 10 s50 rfl (by decide) rfl
theorem blk51 : blockOK (mom3 sc nt) (supp3 sc nt) W b51.cols b51.rows b51.n s51 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 51 b51 b51L 20 s51 rfl (by decide) rfl
theorem blk52 : blockOK (mom3 sc nt) (supp3 sc nt) W b52.cols b52.rows b52.n s52 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 52 b52 b52L 4 s52 rfl (by decide) rfl
theorem blk53 : blockOK (mom3 sc nt) (supp3 sc nt) W b53.cols b53.rows b53.n s53 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 53 b53 b53L 10 s53 rfl (by decide) rfl
theorem blk54 : blockOK (mom3 sc nt) (supp3 sc nt) W b54.cols b54.rows b54.n s54 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 54 b54 b54L 10 s54 rfl (by decide) rfl
theorem blk55 : blockOK (mom3 sc nt) (supp3 sc nt) W b55.cols b55.rows b55.n s55 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 55 b55 b55L 20 s55 rfl (by decide) rfl
theorem blk56 : blockOK (mom3 sc nt) (supp3 sc nt) W b56.cols b56.rows b56.n s56 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 56 b56 b56L 4 s56 rfl (by decide) rfl
theorem blk57 : blockOK (mom3 sc nt) (supp3 sc nt) W b57.cols b57.rows b57.n s57 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 57 b57 b57L 10 s57 rfl (by decide) rfl
theorem blk58 : blockOK (mom3 sc nt) (supp3 sc nt) W b58.cols b58.rows b58.n s58 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 58 b58 b58L 4 s58 rfl (by decide) rfl
theorem blk59 : blockOK (mom3 sc nt) (supp3 sc nt) W b59.cols b59.rows b59.n s59 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 59 b59 b59L 4 s59 rfl (by decide) rfl
theorem blk60 : blockOK (mom3 sc nt) (supp3 sc nt) W b60.cols b60.rows b60.n s60 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 60 b60 b60L 10 s60 rfl (by decide) rfl
theorem blk61 : blockOK (mom3 sc nt) (supp3 sc nt) W b61.cols b61.rows b61.n s61 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 61 b61 b61L 8 s61 rfl (by decide) rfl
theorem blk62 : blockOK (mom3 sc nt) (supp3 sc nt) W b62.cols b62.rows b62.n s62 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 62 b62 b62L 8 s62 rfl (by decide) rfl
theorem blk63 : blockOK (mom3 sc nt) (supp3 sc nt) W b63.cols b63.rows b63.n s63 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 63 b63 b63L 6 s63 rfl (by decide) rfl
theorem blk64 : blockOK (mom3 sc nt) (supp3 sc nt) W b64.cols b64.rows b64.n s64 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 64 b64 b64L 6 s64 rfl (by decide) rfl
theorem blk65 : blockOK (mom3 sc nt) (supp3 sc nt) W b65.cols b65.rows b65.n s65 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 65 b65 b65L 4 s65 rfl (by decide) rfl
theorem blk66 : blockOK (mom3 sc nt) (supp3 sc nt) W b66.cols b66.rows b66.n s66 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 66 b66 b66L 4 s66 rfl (by decide) rfl
theorem blk67 : blockOK (mom3 sc nt) (supp3 sc nt) W b67.cols b67.rows b67.n s67 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 67 b67 b67L 2 s67 rfl (by decide) rfl
theorem blk68 : blockOK (mom3 sc nt) (supp3 sc nt) W b68.cols b68.rows b68.n s68 = true :=
  allBlkKeysOK_get_eq (mom3 sc nt) (supp3 sc nt) W blkSpecs all_blks_ok 68 b68 b68L 2 s68 rfl (by decide) rfl

end Thomson.CapW7
