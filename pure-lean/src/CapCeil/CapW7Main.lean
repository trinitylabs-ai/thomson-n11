import CapCeil.CapW7Chk
import CapCeil.CapW7Cert
import CapCeil.CapW7Blk1
import CapCeil.CapW7Blk2
import CapCeil.CapW7Blk3

/-! # Covering radius w7: `(3, 8)` marked-cap energy lower bound -/

namespace Thomson.CapW7
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3 Thomson.CapFast
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open Thomson.Cap55 (legS)
open Thomson.Cap7 (cstOK2)


theorem psd_all (c : Cfg3) {s : ℝ} (H : Hyp3 sc c s) (lam : Fin 3 → ℝ)
    (hs1 : ((5735759 / 10000000 : ℚ) : ℝ) ≤ s) (hs2 : s ≤ ((23933 / 40000 : ℚ) : ℝ))
    (hlam0 : ∀ a, 0 ≤ lam a) (hlam1 : ∑ a : Fin 3, lam a = 1)
    (hcomb : ∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k) :
    ∀ b ∈ cert.psd, PSDn (Mf b (loc b (ext (yv3 sc nt c)))) b.n := by
  have hs0 : (0 : ℝ) ≤ s := le_trans (by norm_num : (0 : ℝ) ≤ (5735759 / 10000000 : ℚ)) hs1
  have p0 : PSDn (Mf b0 (loc b0 (ext (yv3 sc nt c)))) b0.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b0.cols b0.rows b0.n 0 _ 2 (-1) blk0 (by norm_num) wchk_2 (by norm_num)
  have p1 : PSDn (Mf b1 (loc b1 (ext (yv3 sc nt c)))) b1.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b1.cols b1.rows b1.n 0 _ 1 (1) blk1 (by norm_num) wchk_1 (by norm_num)
  have p2 : PSDn (Mf b2 (loc b2 (ext (yv3 sc nt c)))) b2.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b2.cols b2.rows b2.n 1 _ 2 (-1) blk2 (by norm_num) wchk_2 (by norm_num)
  have p3 : PSDn (Mf b3 (loc b3 (ext (yv3 sc nt c)))) b3.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b3.cols b3.rows b3.n 1 _ 1 (1) blk3 (by norm_num) wchk_1 (by norm_num)
  have p4 : PSDn (Mf b4 (loc b4 (ext (yv3 sc nt c)))) b4.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b4.cols b4.rows b4.n 2 _ 2 (-1) blk4 (by norm_num) wchk_2 (by norm_num)
  have p5 : PSDn (Mf b5 (loc b5 (ext (yv3 sc nt c)))) b5.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b5.cols b5.rows b5.n 2 _ 1 (1) blk5 (by norm_num) wchk_1 (by norm_num)
  have p6 : PSDn (Mf b6 (loc b6 (ext (yv3 sc nt c)))) b6.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b6.cols b6.rows b6.n 3 _ 2 (-1) blk6 (by norm_num) wchk_2 (by norm_num)
  have p7 : PSDn (Mf b7 (loc b7 (ext (yv3 sc nt c)))) b7.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b7.cols b7.rows b7.n 3 _ 1 (1) blk7 (by norm_num) wchk_1 (by norm_num)
  have p8 : PSDn (Mf b8 (loc b8 (ext (yv3 sc nt c)))) b8.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b8.cols b8.rows b8.n 4 _ 2 (-1) blk8 (by norm_num) wchk_2 (by norm_num)
  have p9 : PSDn (Mf b9 (loc b9 (ext (yv3 sc nt c)))) b9.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact chord3_psd sc sc3 nt c H W b9.cols b9.rows b9.n 4 _ 1 (1) blk9 (by norm_num) wchk_1 (by norm_num)
  have p10 : PSDn (Mf b10 (loc b10 (ext (yv3 sc nt c)))) b10.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_bb sc sc3 nt c H W b10.cols b10.rows b10.n _ 0 blk10 wchk_0
  have p11 : PSDn (Mf b11 (loc b11 (ext (yv3 sc nt c)))) b11.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_bb sc sc3 nt c H W b11.cols b11.rows b11.n _ 6 blk11 wchk_6
  have p12 : PSDn (Mf b12 (loc b12 (ext (yv3 sc nt c)))) b12.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_bb sc sc3 nt c H W b12.cols b12.rows b12.n _ 3 blk12 wchk_3
  have p13 : PSDn (Mf b13 (loc b13 (ext (yv3 sc nt c)))) b13.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int2_bb sc sc3 nt c H W b13.cols b13.rows b13.n _ 5 blk13 wchk_5
  have p14 : PSDn (Mf b14 (loc b14 (ext (yv3 sc nt c)))) b14.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_bo3 sc sc3 nt c H W b14.cols b14.rows b14.n _ 0 blk14 wchk_0
  have p15 : PSDn (Mf b15 (loc b15 (ext (yv3 sc nt c)))) b15.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_bo3 sc sc3 nt c H W b15.cols b15.rows b15.n _ 7 blk15 wchk_7
  have p16 : PSDn (Mf b16 (loc b16 (ext (yv3 sc nt c)))) b16.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_bo3 sc sc3 nt c H W b16.cols b16.rows b16.n _ 3 blk16 wchk_3
  have p17 : PSDn (Mf b17 (loc b17 (ext (yv3 sc nt c)))) b17.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int1_bo3 sc sc3 nt c H W b17.cols b17.rows b17.n _ 4 blk17 wchk_4
  have p18 : PSDn (Mf b18 (loc b18 (ext (yv3 sc nt c)))) b18.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int2_bo3 sc sc3 nt c H W b18.cols b18.rows b18.n _ 5 blk18 wchk_5
  have p19 : PSDn (Mf b19 (loc b19 (ext (yv3 sc nt c)))) b19.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact out_bo3 sc sc3 nt c H W b19.cols b19.rows b19.n _ 10 blk19 (ev3_out3 sc 10 W wchk_10)
  have p20 : PSDn (Mf b20 (loc b20 (ext (yv3 sc nt c)))) b20.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_bo3 sc sc3 nt c H W b20.cols b20.rows b20.n _ 11 (-1) (-1) (by norm_num) (by norm_num) blk20 (ev3_lat3 (-1) (-1) 11 W wchk_11)
  have p21 : PSDn (Mf b21 (loc b21 (ext (yv3 sc nt c)))) b21.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_bo3 sc sc3 nt c H W b21.cols b21.rows b21.n _ 12 (-1) (1) (by norm_num) (by norm_num) blk21 (ev3_lat3 (-1) (1) 12 W wchk_12)
  have p22 : PSDn (Mf b22 (loc b22 (ext (yv3 sc nt c)))) b22.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_bo3 sc sc3 nt c H W b22.cols b22.rows b22.n _ 13 (1) (-1) (by norm_num) (by norm_num) blk22 (ev3_lat3 (1) (-1) 13 W wchk_13)
  have p23 : PSDn (Mf b23 (loc b23 (ext (yv3 sc nt c)))) b23.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_bo3 sc sc3 nt c H W b23.cols b23.rows b23.n _ 14 (1) (1) (by norm_num) (by norm_num) blk23 (ev3_lat3 (1) (1) 14 W wchk_14)
  have p24 : PSDn (Mf b24 (loc b24 (ext (yv3 sc nt c)))) b24.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_oo3_lin sc sc3 nt c H W b24.cols b24.rows b24.n 0 bas24 P24 blk24 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0
  have p25 : PSDn (Mf b25 (loc b25 (ext (yv3 sc nt c)))) b25.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_oo3_lin sc sc3 nt c H W b25.cols b25.rows b25.n 0 bas25 P25 blk25 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0
  have p26 : PSDn (Mf b26 (loc b26 (ext (yv3 sc nt c)))) b26.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_oo3_lin sc sc3 nt c H W b26.cols b26.rows b26.n 8 bas26 P26 blk26 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_8
  have p27 : PSDn (Mf b27 (loc b27 (ext (yv3 sc nt c)))) b27.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_oo3_lin sc sc3 nt c H W b27.cols b27.rows b27.n 8 bas27 P27 blk27 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_8
  have p28 : PSDn (Mf b28 (loc b28 (ext (yv3 sc nt c)))) b28.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int2_oo3_lin sc sc3 nt c H W b28.cols b28.rows b28.n 5 bas28 P28 blk28 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_5
  have p29 : PSDn (Mf b29 (loc b29 (ext (yv3 sc nt c)))) b29.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int2_oo3_lin sc sc3 nt c H W b29.cols b29.rows b29.n 5 bas29 P29 blk29 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_5
  have p30 : PSDn (Mf b30 (loc b30 (ext (yv3 sc nt c)))) b30.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_oo3_lin sc sc3 nt c H W b30.cols b30.rows b30.n 14 bas30 P30 (1) (1) (by norm_num) (by norm_num) blk30 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) (ev3_lat3 (1) (1) 14 W wchk_14)
  have p31 : PSDn (Mf b31 (loc b31 (ext (yv3 sc nt c)))) b31.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_oo3_lin sc sc3 nt c H W b31.cols b31.rows b31.n 14 bas31 P31 (1) (1) (by norm_num) (by norm_num) blk31 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) (ev3_lat3 (1) (1) 14 W wchk_14)
  have p32 : PSDn (Mf b32 (loc b32 (ext (yv3 sc nt c)))) b32.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_oo3_lin sc sc3 nt c H W b32.cols b32.rows b32.n 11 bas32 P32 (-1) (-1) (by norm_num) (by norm_num) blk32 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) (ev3_lat3 (-1) (-1) 11 W wchk_11)
  have p33 : PSDn (Mf b33 (loc b33 (ext (yv3 sc nt c)))) b33.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_oo3_lin sc sc3 nt c H W b33.cols b33.rows b33.n 11 bas33 P33 (-1) (-1) (by norm_num) (by norm_num) blk33 (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) (ev3_lat3 (-1) (-1) 11 W wchk_11)
  have p34 : PSDn (Mf b34 (loc b34 (ext (yv3 sc nt c)))) b34.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_oo3 sc sc3 nt c H W b34.cols b34.rows b34.n _ 3 blk34 wchk_3
  have p35 : PSDn (Mf b35 (loc b35 (ext (yv3 sc nt c)))) b35.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact lat_oo3 sc sc3 nt c H W b35.cols b35.rows b35.n _ 12 (-1) (1) (by norm_num) (by norm_num) blk35 (ev3_lat3 (-1) (1) 12 W wchk_12)
  have p36 : PSDn (Mf b36 (loc b36 (ext (yv3 sc nt c)))) b36.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact cossum_bb sc sc3 nt c H lam hlam0 hlam1 hcomb W b36.cols b36.rows b36.n _ 15 blk36 (by decide) (ev3_cossum sc 15 W wchk_15)
  have p37 : PSDn (Mf b37 (loc b37 (ext (yv3 sc nt c)))) b37.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b37.cols b37.rows 7 0 0 0 0 0 0 P37 blk37
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0 wchk_0 wchk_0 wchk_0 wchk_0
  have p38 : PSDn (Mf b38 (loc b38 (ext (yv3 sc nt c)))) b38.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b38.cols b38.rows 6 1 19 31 37 43 25 P38 blk38
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_19 wchk_31 wchk_37 wchk_43 wchk_25
  have p39 : PSDn (Mf b39 (loc b39 (ext (yv3 sc nt c)))) b39.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b39.cols b39.rows 5 2 20 32 38 44 26 P39 blk39
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_20 wchk_32 wchk_38 wchk_44 wchk_26
  have p40 : PSDn (Mf b40 (loc b40 (ext (yv3 sc nt c)))) b40.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b40.cols b40.rows 4 3 21 33 39 45 27 P40 blk40
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_21 wchk_33 wchk_39 wchk_45 wchk_27
  have p41 : PSDn (Mf b41 (loc b41 (ext (yv3 sc nt c)))) b41.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b41.cols b41.rows 3 4 22 34 40 46 28 P41 blk41
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_22 wchk_34 wchk_40 wchk_46 wchk_28
  have p42 : PSDn (Mf b42 (loc b42 (ext (yv3 sc nt c)))) b42.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b42.cols b42.rows 2 5 23 35 41 47 29 P42 blk42
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_23 wchk_35 wchk_41 wchk_47 wchk_29
  have p43 : PSDn (Mf b43 (loc b43 (ext (yv3 sc nt c)))) b43.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b43.cols b43.rows 1 6 24 36 42 48 30 P43 blk43
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_24 wchk_36 wchk_42 wchk_48 wchk_30
  have p44 : PSDn (Mf b44 (loc b44 (ext (yv3 sc nt c)))) b44.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b44.cols b44.rows b44.n 0 _ 0 blk44 wchk_0
  have p45 : PSDn (Mf b45 (loc b45 (ext (yv3 sc nt c)))) b45.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b45.cols b45.rows b45.n 0 _ 9 (by norm_num) blk45 wchk_9
  have p46 : PSDn (Mf b46 (loc b46 (ext (yv3 sc nt c)))) b46.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b46.cols b46.rows b46.n 0 _ 3 (by norm_num) blk46 wchk_3
  have p47 : PSDn (Mf b47 (loc b47 (ext (yv3 sc nt c)))) b47.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b47.cols b47.rows b47.n 1 _ 0 blk47 wchk_0
  have p48 : PSDn (Mf b48 (loc b48 (ext (yv3 sc nt c)))) b48.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b48.cols b48.rows b48.n 1 _ 9 (by norm_num) blk48 wchk_9
  have p49 : PSDn (Mf b49 (loc b49 (ext (yv3 sc nt c)))) b49.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b49.cols b49.rows b49.n 1 _ 3 (by norm_num) blk49 wchk_3
  have p50 : PSDn (Mf b50 (loc b50 (ext (yv3 sc nt c)))) b50.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int1_tr sc sc3 nt c H W b50.cols b50.rows b50.n 1 _ 4 (by norm_num) blk50 wchk_4
  have p51 : PSDn (Mf b51 (loc b51 (ext (yv3 sc nt c)))) b51.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b51.cols b51.rows b51.n 2 _ 0 blk51 wchk_0
  have p52 : PSDn (Mf b52 (loc b52 (ext (yv3 sc nt c)))) b52.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b52.cols b52.rows b52.n 2 _ 9 (by norm_num) blk52 wchk_9
  have p53 : PSDn (Mf b53 (loc b53 (ext (yv3 sc nt c)))) b53.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b53.cols b53.rows b53.n 2 _ 3 (by norm_num) blk53 wchk_3
  have p54 : PSDn (Mf b54 (loc b54 (ext (yv3 sc nt c)))) b54.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int2_tr sc sc3 nt c H W b54.cols b54.rows b54.n 2 _ 5 (by norm_num) blk54 wchk_5
  have p55 : PSDn (Mf b55 (loc b55 (ext (yv3 sc nt c)))) b55.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b55.cols b55.rows b55.n 3 _ 0 blk55 wchk_0
  have p56 : PSDn (Mf b56 (loc b56 (ext (yv3 sc nt c)))) b56.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b56.cols b56.rows b56.n 3 _ 9 (by norm_num) blk56 wchk_9
  have p57 : PSDn (Mf b57 (loc b57 (ext (yv3 sc nt c)))) b57.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b57.cols b57.rows b57.n 3 _ 3 (by norm_num) blk57 wchk_3
  have p58 : PSDn (Mf b58 (loc b58 (ext (yv3 sc nt c)))) b58.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact circ_lo_bbb sc sc3 nt c H (5735759 / 10000000 : ℚ) (by norm_num) hs1 W b58.cols b58.rows b58.n _ 16 blk58 (ev3_circ_lo sc (5735759 / 10000000 : ℚ) 16 W wchk_16)
  have p59 : PSDn (Mf b59 (loc b59 (ext (yv3 sc nt c)))) b59.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact circ_hi_bbb sc sc3 nt c H (23933 / 40000 : ℚ) hs0 hs2 W b59.cols b59.rows b59.n _ 17 blk59 (ev3_circ_hi sc (23933 / 40000 : ℚ) 17 W wchk_17)
  have p60 : PSDn (Mf b60 (loc b60 (ext (yv3 sc nt c)))) b60.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bary_bbb sc sc3 nt c H lam hlam0 hlam1 hcomb W b60.cols b60.rows b60.n _ 18 blk60 (ev3_bary sc 18 W wchk_18)
  have p61 : PSDn (Mf b61 (loc b61 (ext (yv3 sc nt c)))) b61.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b61.cols b61.rows 0 4 0 0 0 0 0 0 P61 blk61
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0 wchk_0 wchk_0 wchk_0 wchk_0
  have p62 : PSDn (Mf b62 (loc b62 (ext (yv3 sc nt c)))) b62.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b62.cols b62.rows 0 4 0 0 0 0 0 0 0 0 P62 blk62
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0 wchk_0 wchk_0 wchk_0 wchk_0 wchk_0 wchk_0
  have p63 : PSDn (Mf b63 (loc b63 (ext (yv3 sc nt c)))) b63.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b63.cols b63.rows 0 3 1 19 49 52 67 70 P63 blk63
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_19 wchk_49 wchk_52 wchk_67 wchk_70
  have p64 : PSDn (Mf b64 (loc b64 (ext (yv3 sc nt c)))) b64.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b64.cols b64.rows 0 3 1 25 55 58 61 64 67 70 P64 blk64
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_25 wchk_55 wchk_58 wchk_61 wchk_64 wchk_67 wchk_70
  have p65 : PSDn (Mf b65 (loc b65 (ext (yv3 sc nt c)))) b65.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b65.cols b65.rows 0 2 2 20 50 53 68 71 P65 blk65
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_20 wchk_50 wchk_53 wchk_68 wchk_71
  have p66 : PSDn (Mf b66 (loc b66 (ext (yv3 sc nt c)))) b66.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b66.cols b66.rows 0 2 2 26 56 59 62 65 68 71 P66 blk66
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_26 wchk_56 wchk_59 wchk_62 wchk_65 wchk_68 wchk_71
  have p67 : PSDn (Mf b67 (loc b67 (ext (yv3 sc nt c)))) b67.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b67.cols b67.rows 0 1 3 21 51 54 69 72 P67 blk67
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_21 wchk_51 wchk_54 wchk_69 wchk_72
  have p68 : PSDn (Mf b68 (loc b68 (ext (yv3 sc nt c)))) b68.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b68.cols b68.rows 0 1 3 27 57 60 63 66 69 72 P68 blk68
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_27 wchk_57 wchk_60 wchk_63 wchk_66 wchk_69 wchk_72
  exact (Thomson.StarInst7.allPSD_cons p0 (Thomson.StarInst7.allPSD_cons p1 (Thomson.StarInst7.allPSD_cons p2 (Thomson.StarInst7.allPSD_cons p3 (Thomson.StarInst7.allPSD_cons p4 (Thomson.StarInst7.allPSD_cons p5 (Thomson.StarInst7.allPSD_cons p6 (Thomson.StarInst7.allPSD_cons p7 (Thomson.StarInst7.allPSD_cons p8 (Thomson.StarInst7.allPSD_cons p9 (Thomson.StarInst7.allPSD_cons p10 (Thomson.StarInst7.allPSD_cons p11 (Thomson.StarInst7.allPSD_cons p12 (Thomson.StarInst7.allPSD_cons p13 (Thomson.StarInst7.allPSD_cons p14 (Thomson.StarInst7.allPSD_cons p15 (Thomson.StarInst7.allPSD_cons p16 (Thomson.StarInst7.allPSD_cons p17 (Thomson.StarInst7.allPSD_cons p18 (Thomson.StarInst7.allPSD_cons p19 (Thomson.StarInst7.allPSD_cons p20 (Thomson.StarInst7.allPSD_cons p21 (Thomson.StarInst7.allPSD_cons p22 (Thomson.StarInst7.allPSD_cons p23 (Thomson.StarInst7.allPSD_cons p24 (Thomson.StarInst7.allPSD_cons p25 (Thomson.StarInst7.allPSD_cons p26 (Thomson.StarInst7.allPSD_cons p27 (Thomson.StarInst7.allPSD_cons p28 (Thomson.StarInst7.allPSD_cons p29 (Thomson.StarInst7.allPSD_cons p30 (Thomson.StarInst7.allPSD_cons p31 (Thomson.StarInst7.allPSD_cons p32 (Thomson.StarInst7.allPSD_cons p33 (Thomson.StarInst7.allPSD_cons p34 (Thomson.StarInst7.allPSD_cons p35 (Thomson.StarInst7.allPSD_cons p36 (Thomson.StarInst7.allPSD_cons p37 (Thomson.StarInst7.allPSD_cons p38 (Thomson.StarInst7.allPSD_cons p39 (Thomson.StarInst7.allPSD_cons p40 (Thomson.StarInst7.allPSD_cons p41 (Thomson.StarInst7.allPSD_cons p42 (Thomson.StarInst7.allPSD_cons p43 (Thomson.StarInst7.allPSD_cons p44 (Thomson.StarInst7.allPSD_cons p45 (Thomson.StarInst7.allPSD_cons p46 (Thomson.StarInst7.allPSD_cons p47 (Thomson.StarInst7.allPSD_cons p48 (Thomson.StarInst7.allPSD_cons p49 (Thomson.StarInst7.allPSD_cons p50 (Thomson.StarInst7.allPSD_cons p51 (Thomson.StarInst7.allPSD_cons p52 (Thomson.StarInst7.allPSD_cons p53 (Thomson.StarInst7.allPSD_cons p54 (Thomson.StarInst7.allPSD_cons p55 (Thomson.StarInst7.allPSD_cons p56 (Thomson.StarInst7.allPSD_cons p57 (Thomson.StarInst7.allPSD_cons p58 (Thomson.StarInst7.allPSD_cons p59 (Thomson.StarInst7.allPSD_cons p60 (Thomson.StarInst7.allPSD_cons p61 (Thomson.StarInst7.allPSD_cons p62 (Thomson.StarInst7.allPSD_cons p63 (Thomson.StarInst7.allPSD_cons p64 (Thomson.StarInst7.allPSD_cons p65 (Thomson.StarInst7.allPSD_cons p66 (Thomson.StarInst7.allPSD_cons p67 (Thomson.StarInst7.allPSD_cons p68 (fun _ hb => absurd hb (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem nn_all (c : Cfg3) : ∀ p ∈ cert.nn, 0 ≤ rval p.2 (ext (yv3 sc nt c)) := by
  intro p hp; have e : cert.nn = [] := rfl; rw [e] at hp; simp at hp

theorem box_all (c : Cfg3) {s : ℝ} (H : Hyp3 sc c s) :
    ∀ j < cert.obj.length, |yv3 sc nt c j| ≤ (cert.lim.getD j 0 : ℝ) := by
  intro j hj
  have e1 : cert.obj = obj := rfl
  have hj' : j < 5 * sc.BLK + 4 * TBLK nt := by rw [e1, obj, List.length_map, List.length_range] at hj; exact hj
  have e2 : cert.lim = lim := rfl
  rw [e2, lim, Thomson.StarInst7.getD_map_range _ _ _ hj']
  exact box3 sc sc3 nt c H limT lim1 hw_box j hj'

theorem mainW (c : Cfg3) (s : ℝ) (lam : Fin 3 → ℝ)
    (hy : dot3 c.y c.y = 1) (hb : ∀ a, dot3 (c.b a) (c.b a) = 1) (ho : ∀ m, dot3 (c.o m) (c.o m) = 1)
    (hsB : ∀ a, dot3 c.y (c.b a) = s)
    (hs1 : ((5735759 / 10000000 : ℚ) : ℝ) ≤ s) (hs2 : s ≤ ((23933 / 40000 : ℚ) : ℝ))
    (hout : ∀ m, dot3 c.y (c.o m) ≤ s)
    (hbb : ∀ a a', a' ≠ a → dot3 (c.b a) (c.b a') ≤ ((283449 / 500000 : ℚ) : ℝ))
    (hbo : ∀ a m, dot3 (c.b a) (c.o m) ≤ ((283449 / 500000 : ℚ) : ℝ))
    (hoo : ∀ m m', m' ≠ m → dot3 (c.o m) (c.o m') ≤ ((283449 / 500000 : ℚ) : ℝ))
    (hlam0 : ∀ a, 0 ≤ lam a) (hlam1 : ∑ a : Fin 3, lam a = 1)
    (hcomb : ∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k) :
    (2537543523133 / 62500000000 : ℝ) ≤
      (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then 1 / chd (c.b a) (c.b a') else 0) / 2 +
      (∑ a : Fin 3, ∑ m : Fin 8, 1 / chd (c.b a) (c.o m)) +
      (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then 1 / chd (c.o m) (c.o m') else 0) / 2 := by
  have H := hyp_of3 sc c s _ _ _ cst0 cst1 cst2 cst3 cst4 (by norm_num) (by norm_num)
    hy hb ho hsB hs1 hs2 hout hbb hbo hoo
  have hB := bound_of_cert cert cert_ok (yv3 sc nt c) (psd_all c H lam hs1 hs2 hlam0 hlam1 hcomb) (nn_all c) (box_all c H)
  have e1 : cert.obj = obj := rfl
  rw [e1, obj, obj_eval3, claim_eq, energy3] at hB
  push_cast at hB; exact hB

end Thomson.CapW7
