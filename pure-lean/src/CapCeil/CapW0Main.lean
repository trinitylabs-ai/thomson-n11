import CapCeil.CapW0Chk
import CapCeil.CapW0Cert
import CapCeil.Cap3ForceNrm
import CapCeil.CapW0Blk1
import CapCeil.CapW0Blk2
import CapCeil.CapW0Blk3
import CapCeil.CapHighChk2
import CapCeil.CapLegL9
import CapCeil.CapLegL10
import CapCeil.CapLegL11

/-! # Covering radius w0: `(3, 8)` marked-cap energy lower bound -/

namespace Thomson.CapW0
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst Thomson.Cap3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open Finset
open Thomson.Cap55 (legS)
open Thomson.Cap7 (cstOK2)

theorem haddW (l : ℕ) (hl : l < 12) : Thomson.CapHigh.nrmM (Thomson.CapHigh.addM l) = [] := by
  by_cases h9 : l < 9
  · exact Thomson.CapHigh.add_chk l h9
  rcases (show l = 9 ∨ l = 10 ∨ l = 11 by omega) with h | h | h
  · subst h; exact Thomson.CapHigh.add_chk_9
  · subst h; exact Thomson.CapHigh.add_chk_10
  · subst h; exact Thomson.CapHigh.add_chk_11

theorem psd_all (c : Cfg3) {s : ℝ} (H : Hyp3 sc c s) (lam : Fin 3 → ℝ)
    (hs1 : ((619093 / 1000000 : ℚ) : ℝ) ≤ s) (hs2 : s ≤ ((6225151 / 10000000 : ℚ) : ℝ))
    (hlam0 : ∀ a, 0 ≤ lam a) (hlam1 : ∑ a : Fin 3, lam a = 1)
    (hcomb : ∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k) :
    ∀ b ∈ cert.psd, PSDn (Mf b (loc b (ext (yv3 sc nt c)))) b.n := by
  have hs0 : (0 : ℝ) ≤ s := le_trans (by norm_num : (0 : ℝ) ≤ (619093 / 1000000 : ℚ)) hs1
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
    exact bv3_psd sc sc3 nt c H W b37.cols b37.rows 8 0 0 0 0 0 0 P37 blk37
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0 wchk_0 wchk_0 wchk_0 wchk_0
  have p38 : PSDn (Mf b38 (loc b38 (ext (yv3 sc nt c)))) b38.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b38.cols b38.rows 7 1 19 33 40 47 26 P38 blk38
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_19 wchk_33 wchk_40 wchk_47 wchk_26
  have p39 : PSDn (Mf b39 (loc b39 (ext (yv3 sc nt c)))) b39.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b39.cols b39.rows 6 2 20 34 41 48 27 P39 blk39
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_20 wchk_34 wchk_41 wchk_48 wchk_27
  have p40 : PSDn (Mf b40 (loc b40 (ext (yv3 sc nt c)))) b40.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b40.cols b40.rows 5 3 21 35 42 49 28 P40 blk40
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_21 wchk_35 wchk_42 wchk_49 wchk_28
  have p41 : PSDn (Mf b41 (loc b41 (ext (yv3 sc nt c)))) b41.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b41.cols b41.rows 4 4 22 36 43 50 29 P41 blk41
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_22 wchk_36 wchk_43 wchk_50 wchk_29
  have p42 : PSDn (Mf b42 (loc b42 (ext (yv3 sc nt c)))) b42.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b42.cols b42.rows 3 5 23 37 44 51 30 P42 blk42
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_23 wchk_37 wchk_44 wchk_51 wchk_30
  have p43 : PSDn (Mf b43 (loc b43 (ext (yv3 sc nt c)))) b43.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b43.cols b43.rows 2 6 24 38 45 52 31 P43 blk43
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_24 wchk_38 wchk_45 wchk_52 wchk_31
  have p44 : PSDn (Mf b44 (loc b44 (ext (yv3 sc nt c)))) b44.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bv3_psd sc sc3 nt c H W b44.cols b44.rows 1 7 25 39 46 53 32 P44 blk44
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_25 wchk_39 wchk_46 wchk_53 wchk_32
  have p45 : PSDn (Mf b45 (loc b45 (ext (yv3 sc nt c)))) b45.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b45.cols b45.rows 1 0 94 105 116 P45
      (haddW 1 (by norm_num)) (wA_ok 1 (by norm_num)) blk45 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_94 wchk_105 wchk_116
  have p46 : PSDn (Mf b46 (loc b46 (ext (yv3 sc nt c)))) b46.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b46.cols b46.rows 2 0 95 106 117 P46
      (haddW 2 (by norm_num)) (wA_ok 2 (by norm_num)) blk46 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_95 wchk_106 wchk_117
  have p47 : PSDn (Mf b47 (loc b47 (ext (yv3 sc nt c)))) b47.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b47.cols b47.rows 3 0 96 107 118 P47
      (haddW 3 (by norm_num)) (wA_ok 3 (by norm_num)) blk47 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_96 wchk_107 wchk_118
  have p48 : PSDn (Mf b48 (loc b48 (ext (yv3 sc nt c)))) b48.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b48.cols b48.rows 4 0 97 108 119 P48
      (haddW 4 (by norm_num)) (wA_ok 4 (by norm_num)) blk48 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_97 wchk_108 wchk_119
  have p49 : PSDn (Mf b49 (loc b49 (ext (yv3 sc nt c)))) b49.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b49.cols b49.rows 5 0 98 109 120 P49
      (haddW 5 (by norm_num)) (wA_ok 5 (by norm_num)) blk49 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_98 wchk_109 wchk_120
  have p50 : PSDn (Mf b50 (loc b50 (ext (yv3 sc nt c)))) b50.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b50.cols b50.rows 6 0 99 110 121 P50
      (haddW 6 (by norm_num)) (wA_ok 6 (by norm_num)) blk50 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_99 wchk_110 wchk_121
  have p51 : PSDn (Mf b51 (loc b51 (ext (yv3 sc nt c)))) b51.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b51.cols b51.rows 7 0 100 111 122 P51
      (haddW 7 (by norm_num)) (wA_ok 7 (by norm_num)) blk51 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_100 wchk_111 wchk_122
  have p52 : PSDn (Mf b52 (loc b52 (ext (yv3 sc nt c)))) b52.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b52.cols b52.rows 8 0 101 112 123 P52
      (haddW 8 (by norm_num)) (wA_ok 8 (by norm_num)) blk52 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_101 wchk_112 wchk_123
  have p53 : PSDn (Mf b53 (loc b53 (ext (yv3 sc nt c)))) b53.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b53.cols b53.rows 9 0 102 113 124 P53
      (haddW 9 (by norm_num)) (wA_ok 9 (by norm_num)) blk53 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_102 wchk_113 wchk_124
  have p54 : PSDn (Mf b54 (loc b54 (ext (yv3 sc nt c)))) b54.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b54.cols b54.rows 10 0 103 114 125 P54
      (haddW 10 (by norm_num)) (wA_ok 10 (by norm_num)) blk54 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_103 wchk_114 wchk_125
  have p55 : PSDn (Mf b55 (loc b55 (ext (yv3 sc nt c)))) b55.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact sph3_psd sc sc3 nt c H W b55.cols b55.rows 11 0 104 115 126 P55
      (haddW 11 (by norm_num)) (wA_ok 11 (by norm_num)) blk55 rfl rfl rfl rfl rfl rfl
      wchk_0 wchk_104 wchk_115 wchk_126
  have p56 : PSDn (Mf b56 (loc b56 (ext (yv3 sc nt c)))) b56.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b56.cols b56.rows b56.n 0 _ 0 blk56 wchk_0
  have p57 : PSDn (Mf b57 (loc b57 (ext (yv3 sc nt c)))) b57.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b57.cols b57.rows b57.n 0 _ 9 (by norm_num) blk57 wchk_9
  have p58 : PSDn (Mf b58 (loc b58 (ext (yv3 sc nt c)))) b58.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b58.cols b58.rows b58.n 0 _ 3 (by norm_num) blk58 wchk_3
  have p59 : PSDn (Mf b59 (loc b59 (ext (yv3 sc nt c)))) b59.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b59.cols b59.rows b59.n 1 _ 0 blk59 wchk_0
  have p60 : PSDn (Mf b60 (loc b60 (ext (yv3 sc nt c)))) b60.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b60.cols b60.rows b60.n 1 _ 9 (by norm_num) blk60 wchk_9
  have p61 : PSDn (Mf b61 (loc b61 (ext (yv3 sc nt c)))) b61.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b61.cols b61.rows b61.n 1 _ 3 (by norm_num) blk61 wchk_3
  have p62 : PSDn (Mf b62 (loc b62 (ext (yv3 sc nt c)))) b62.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int1_tr sc sc3 nt c H W b62.cols b62.rows b62.n 1 _ 4 (by norm_num) blk62 wchk_4
  have p63 : PSDn (Mf b63 (loc b63 (ext (yv3 sc nt c)))) b63.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b63.cols b63.rows b63.n 2 _ 0 blk63 wchk_0
  have p64 : PSDn (Mf b64 (loc b64 (ext (yv3 sc nt c)))) b64.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b64.cols b64.rows b64.n 2 _ 9 (by norm_num) blk64 wchk_9
  have p65 : PSDn (Mf b65 (loc b65 (ext (yv3 sc nt c)))) b65.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b65.cols b65.rows b65.n 2 _ 3 (by norm_num) blk65 wchk_3
  have p66 : PSDn (Mf b66 (loc b66 (ext (yv3 sc nt c)))) b66.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int2_tr sc sc3 nt c H W b66.cols b66.rows b66.n 2 _ 5 (by norm_num) blk66 wchk_5
  have p67 : PSDn (Mf b67 (loc b67 (ext (yv3 sc nt c)))) b67.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact mass_tr sc sc3 nt c H W b67.cols b67.rows b67.n 3 _ 0 blk67 wchk_0
  have p68 : PSDn (Mf b68 (loc b68 (ext (yv3 sc nt c)))) b68.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact det_tr sc sc3 nt c H W b68.cols b68.rows b68.n 3 _ 9 (by norm_num) blk68 wchk_9
  have p69 : PSDn (Mf b69 (loc b69 (ext (yv3 sc nt c)))) b69.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact int0_tr sc sc3 nt c H W b69.cols b69.rows b69.n 3 _ 3 (by norm_num) blk69 wchk_3
  have p70 : PSDn (Mf b70 (loc b70 (ext (yv3 sc nt c)))) b70.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact circ_lo_bbb sc sc3 nt c H (619093 / 1000000 : ℚ) (by norm_num) hs1 W b70.cols b70.rows b70.n _ 16 blk70 (ev3_circ_lo sc (619093 / 1000000 : ℚ) 16 W wchk_16)
  have p71 : PSDn (Mf b71 (loc b71 (ext (yv3 sc nt c)))) b71.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact circ_hi_bbb sc sc3 nt c H (6225151 / 10000000 : ℚ) hs0 hs2 W b71.cols b71.rows b71.n _ 17 blk71 (ev3_circ_hi sc (6225151 / 10000000 : ℚ) 17 W wchk_17)
  have p72 : PSDn (Mf b72 (loc b72 (ext (yv3 sc nt c)))) b72.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact bary_bbb sc sc3 nt c H lam hlam0 hlam1 hcomb W b72.cols b72.rows b72.n _ 18 blk72 (ev3_bary sc 18 W wchk_18)
  have p73 : PSDn (Mf b73 (loc b73 (ext (yv3 sc nt c)))) b73.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b73.cols b73.rows 8 6 0 0 0 0 0 0 P73 blk73
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0 wchk_0 wchk_0 wchk_0 wchk_0
  have p74 : PSDn (Mf b74 (loc b74 (ext (yv3 sc nt c)))) b74.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b74.cols b74.rows 8 6 0 0 0 0 0 0 0 0 P74 blk74
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_0 wchk_0 wchk_0 wchk_0 wchk_0 wchk_0 wchk_0
  have p75 : PSDn (Mf b75 (loc b75 (ext (yv3 sc nt c)))) b75.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b75.cols b75.rows 7 5 1 19 54 59 84 89 P75 blk75
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_19 wchk_54 wchk_59 wchk_84 wchk_89
  have p76 : PSDn (Mf b76 (loc b76 (ext (yv3 sc nt c)))) b76.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b76.cols b76.rows 7 5 1 26 64 69 74 79 84 89 P76 blk76
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_26 wchk_64 wchk_69 wchk_74 wchk_79 wchk_84 wchk_89
  have p77 : PSDn (Mf b77 (loc b77 (ext (yv3 sc nt c)))) b77.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b77.cols b77.rows 6 4 2 20 55 60 85 90 P77 blk77
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_20 wchk_55 wchk_60 wchk_85 wchk_90
  have p78 : PSDn (Mf b78 (loc b78 (ext (yv3 sc nt c)))) b78.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b78.cols b78.rows 6 4 2 27 65 70 75 80 85 90 P78 blk78
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_27 wchk_65 wchk_70 wchk_75 wchk_80 wchk_85 wchk_90
  have p79 : PSDn (Mf b79 (loc b79 (ext (yv3 sc nt c)))) b79.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b79.cols b79.rows 5 3 3 21 56 61 86 91 P79 blk79
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_21 wchk_56 wchk_61 wchk_86 wchk_91
  have p80 : PSDn (Mf b80 (loc b80 (ext (yv3 sc nt c)))) b80.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b80.cols b80.rows 5 3 3 28 66 71 76 81 86 91 P80 blk80
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_28 wchk_66 wchk_71 wchk_76 wchk_81 wchk_86 wchk_91
  have p81 : PSDn (Mf b81 (loc b81 (ext (yv3 sc nt c)))) b81.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b81.cols b81.rows 4 2 4 22 57 62 87 92 P81 blk81
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_22 wchk_57 wchk_62 wchk_87 wchk_92
  have p82 : PSDn (Mf b82 (loc b82 (ext (yv3 sc nt c)))) b82.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b82.cols b82.rows 4 2 4 29 67 72 77 82 87 92 P82 blk82
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_29 wchk_67 wchk_72 wchk_77 wchk_82 wchk_87 wchk_92
  have p83 : PSDn (Mf b83 (loc b83 (ext (yv3 sc nt c)))) b83.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivB_psd sc sc3 nt c H W b83.cols b83.rows 3 1 5 23 58 63 88 93 P83 blk83
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_23 wchk_58 wchk_63 wchk_88 wchk_93
  have p84 : PSDn (Mf b84 (loc b84 (ext (yv3 sc nt c)))) b84.n := by
    rw [Thomson.StarInst7.Mf_loc]
    exact pivO_psd sc sc3 nt c H W b84.cols b84.rows 3 1 5 30 68 73 78 83 88 93 P84 blk84
      (fun j hj i hi => Thomson.StarInst7.genP_get _ _ j i hj hi) wchk_30 wchk_68 wchk_73 wchk_78 wchk_83 wchk_88 wchk_93
  exact (Thomson.StarInst7.allPSD_cons p0 (Thomson.StarInst7.allPSD_cons p1 (Thomson.StarInst7.allPSD_cons p2 (Thomson.StarInst7.allPSD_cons p3 (Thomson.StarInst7.allPSD_cons p4 (Thomson.StarInst7.allPSD_cons p5 (Thomson.StarInst7.allPSD_cons p6 (Thomson.StarInst7.allPSD_cons p7 (Thomson.StarInst7.allPSD_cons p8 (Thomson.StarInst7.allPSD_cons p9 (Thomson.StarInst7.allPSD_cons p10 (Thomson.StarInst7.allPSD_cons p11 (Thomson.StarInst7.allPSD_cons p12 (Thomson.StarInst7.allPSD_cons p13 (Thomson.StarInst7.allPSD_cons p14 (Thomson.StarInst7.allPSD_cons p15 (Thomson.StarInst7.allPSD_cons p16 (Thomson.StarInst7.allPSD_cons p17 (Thomson.StarInst7.allPSD_cons p18 (Thomson.StarInst7.allPSD_cons p19 (Thomson.StarInst7.allPSD_cons p20 (Thomson.StarInst7.allPSD_cons p21 (Thomson.StarInst7.allPSD_cons p22 (Thomson.StarInst7.allPSD_cons p23 (Thomson.StarInst7.allPSD_cons p24 (Thomson.StarInst7.allPSD_cons p25 (Thomson.StarInst7.allPSD_cons p26 (Thomson.StarInst7.allPSD_cons p27 (Thomson.StarInst7.allPSD_cons p28 (Thomson.StarInst7.allPSD_cons p29 (Thomson.StarInst7.allPSD_cons p30 (Thomson.StarInst7.allPSD_cons p31 (Thomson.StarInst7.allPSD_cons p32 (Thomson.StarInst7.allPSD_cons p33 (Thomson.StarInst7.allPSD_cons p34 (Thomson.StarInst7.allPSD_cons p35 (Thomson.StarInst7.allPSD_cons p36 (Thomson.StarInst7.allPSD_cons p37 (Thomson.StarInst7.allPSD_cons p38 (Thomson.StarInst7.allPSD_cons p39 (Thomson.StarInst7.allPSD_cons p40 (Thomson.StarInst7.allPSD_cons p41 (Thomson.StarInst7.allPSD_cons p42 (Thomson.StarInst7.allPSD_cons p43 (Thomson.StarInst7.allPSD_cons p44 (Thomson.StarInst7.allPSD_cons p45 (Thomson.StarInst7.allPSD_cons p46 (Thomson.StarInst7.allPSD_cons p47 (Thomson.StarInst7.allPSD_cons p48 (Thomson.StarInst7.allPSD_cons p49 (Thomson.StarInst7.allPSD_cons p50 (Thomson.StarInst7.allPSD_cons p51 (Thomson.StarInst7.allPSD_cons p52 (Thomson.StarInst7.allPSD_cons p53 (Thomson.StarInst7.allPSD_cons p54 (Thomson.StarInst7.allPSD_cons p55 (Thomson.StarInst7.allPSD_cons p56 (Thomson.StarInst7.allPSD_cons p57 (Thomson.StarInst7.allPSD_cons p58 (Thomson.StarInst7.allPSD_cons p59 (Thomson.StarInst7.allPSD_cons p60 (Thomson.StarInst7.allPSD_cons p61 (Thomson.StarInst7.allPSD_cons p62 (Thomson.StarInst7.allPSD_cons p63 (Thomson.StarInst7.allPSD_cons p64 (Thomson.StarInst7.allPSD_cons p65 (Thomson.StarInst7.allPSD_cons p66 (Thomson.StarInst7.allPSD_cons p67 (Thomson.StarInst7.allPSD_cons p68 (Thomson.StarInst7.allPSD_cons p69 (Thomson.StarInst7.allPSD_cons p70 (Thomson.StarInst7.allPSD_cons p71 (Thomson.StarInst7.allPSD_cons p72 (Thomson.StarInst7.allPSD_cons p73 (Thomson.StarInst7.allPSD_cons p74 (Thomson.StarInst7.allPSD_cons p75 (Thomson.StarInst7.allPSD_cons p76 (Thomson.StarInst7.allPSD_cons p77 (Thomson.StarInst7.allPSD_cons p78 (Thomson.StarInst7.allPSD_cons p79 (Thomson.StarInst7.allPSD_cons p80 (Thomson.StarInst7.allPSD_cons p81 (Thomson.StarInst7.allPSD_cons p82 (Thomson.StarInst7.allPSD_cons p83 (Thomson.StarInst7.allPSD_cons p84 (fun _ hb => absurd hb (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem fit3_sc (n : ℕ) (E : ℚ)
    (hf : ∀ x : ℝ, (cM : ℝ) - rM ≤ x → x ≤ (cM : ℝ) + rM → |Fr3 x - Thomson.Recip.gS ch3 n ((x - cM) / rM)| ≤ E)
    (t : ℝ) (h1 : ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t) (h2 : t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1) :
    |Fr3 t - Thomson.Recip.gS ch3 n (nx sc 2 t)| ≤ E := by
  unfold nx; rw [hc2_eq, hr2_eq] at h1 h2 ⊢; exact hf t h1 h2

theorem fit1_sc (n : ℕ) (E : ℚ)
    (hf : ∀ x : ℝ, (cM : ℝ) - rM ≤ x → x ≤ (cM : ℝ) + rM → |Thomson.Recip.Fr x - Thomson.Recip.gS ch1 n ((x - cM) / rM)| ≤ E)
    (t : ℝ) (h1 : ((sc.cst 2).1 : ℝ) - (sc.cst 2).2.1 ≤ t) (h2 : t ≤ ((sc.cst 2).1 : ℝ) + (sc.cst 2).2.1) :
    |Thomson.Recip.Fr t - Thomson.Recip.gS ch1 n (nx sc 2 t)| ≤ E := by
  unfold nx; rw [hc2_eq, hr2_eq] at h1 h2 ⊢; exact hf t h1 h2

theorem nn_all (c : Cfg3) {s : ℝ} (H : Hyp3 sc c s) (hst : Thomson.Stationary (pts3 c)) :
    ∀ p ∈ cert.nn, 0 ≤ rval p.2 (ext (yv3 sc nt c)) := by
  have hps0 : ps_nn0 = [⟨E3_12, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (2 / 10), 2, (0, 0, 0), (0, 0, 0), 127⟩, ⟨(1 : ℚ) * (8 / 10), 3, (0, 0, 0), (0, 0, 0), 128⟩] := by norm_num [ps_nn0, E3_12]
  have r0 : 0 ≤ rval row_nn0 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 12 0 0 127 128 E3_12 (1) (by norm_num) row_nn0
      (fit3_sc 12 E3_12 fit3_12) (congrArg (entryRow (mom3 sc nt) W) hps0) (hps0 ▸ nn_ok0) wchk_0 wchk_127 wchk_128
  have hps1 : ps_nn1 = [⟨E3_12, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (2 / 10), 2, (0, 0, 0), (0, 0, 0), 127⟩, ⟨(-1 : ℚ) * (8 / 10), 3, (0, 0, 0), (0, 0, 0), 128⟩] := by norm_num [ps_nn1, E3_12]
  have r1 : 0 ≤ rval row_nn1 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 12 0 0 127 128 E3_12 (-1) (by norm_num) row_nn1
      (fit3_sc 12 E3_12 fit3_12) (congrArg (entryRow (mom3 sc nt) W) hps1) (hps1 ▸ nn_ok1) wchk_0 wchk_127 wchk_128
  have hps2 : ps_nn2 = [⟨E3_11, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (2 / 10), 2, (1, 0, 0), (0, 0, 0), 129⟩, ⟨(1 : ℚ) * (8 / 10), 3, (1, 0, 0), (0, 0, 0), 130⟩] := by norm_num [ps_nn2, E3_11]
  have r2 : 0 ≤ rval row_nn2 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 11 1 0 129 130 E3_11 (1) (by norm_num) row_nn2
      (fit3_sc 11 E3_11 fit3_11) (congrArg (entryRow (mom3 sc nt) W) hps2) (hps2 ▸ nn_ok2) wchk_0 wchk_129 wchk_130
  have hps3 : ps_nn3 = [⟨E3_11, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (2 / 10), 2, (1, 0, 0), (0, 0, 0), 129⟩, ⟨(-1 : ℚ) * (8 / 10), 3, (1, 0, 0), (0, 0, 0), 130⟩] := by norm_num [ps_nn3, E3_11]
  have r3 : 0 ≤ rval row_nn3 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 11 1 0 129 130 E3_11 (-1) (by norm_num) row_nn3
      (fit3_sc 11 E3_11 fit3_11) (congrArg (entryRow (mom3 sc nt) W) hps3) (hps3 ▸ nn_ok3) wchk_0 wchk_129 wchk_130
  have hps4 : ps_nn4 = [⟨E3_10, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (2 / 10), 2, (2, 0, 0), (0, 0, 0), 131⟩, ⟨(1 : ℚ) * (8 / 10), 3, (2, 0, 0), (0, 0, 0), 132⟩] := by norm_num [ps_nn4, E3_10]
  have r4 : 0 ≤ rval row_nn4 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 10 2 0 131 132 E3_10 (1) (by norm_num) row_nn4
      (fit3_sc 10 E3_10 fit3_10) (congrArg (entryRow (mom3 sc nt) W) hps4) (hps4 ▸ nn_ok4) wchk_0 wchk_131 wchk_132
  have hps5 : ps_nn5 = [⟨E3_10, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (2 / 10), 2, (2, 0, 0), (0, 0, 0), 131⟩, ⟨(-1 : ℚ) * (8 / 10), 3, (2, 0, 0), (0, 0, 0), 132⟩] := by norm_num [ps_nn5, E3_10]
  have r5 : 0 ≤ rval row_nn5 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 10 2 0 131 132 E3_10 (-1) (by norm_num) row_nn5
      (fit3_sc 10 E3_10 fit3_10) (congrArg (entryRow (mom3 sc nt) W) hps5) (hps5 ▸ nn_ok5) wchk_0 wchk_131 wchk_132
  have hps6 : ps_nn6 = [⟨E3_9, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (2 / 10), 2, (3, 0, 0), (0, 0, 0), 133⟩, ⟨(1 : ℚ) * (8 / 10), 3, (3, 0, 0), (0, 0, 0), 134⟩] := by norm_num [ps_nn6, E3_9]
  have r6 : 0 ≤ rval row_nn6 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 9 3 0 133 134 E3_9 (1) (by norm_num) row_nn6
      (fit3_sc 9 E3_9 fit3_9) (congrArg (entryRow (mom3 sc nt) W) hps6) (hps6 ▸ nn_ok6) wchk_0 wchk_133 wchk_134
  have hps7 : ps_nn7 = [⟨E3_9, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (2 / 10), 2, (3, 0, 0), (0, 0, 0), 133⟩, ⟨(-1 : ℚ) * (8 / 10), 3, (3, 0, 0), (0, 0, 0), 134⟩] := by norm_num [ps_nn7, E3_9]
  have r7 : 0 ≤ rval row_nn7 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 9 3 0 133 134 E3_9 (-1) (by norm_num) row_nn7
      (fit3_sc 9 E3_9 fit3_9) (congrArg (entryRow (mom3 sc nt) W) hps7) (hps7 ▸ nn_ok7) wchk_0 wchk_133 wchk_134
  have hps8 : ps_nn8 = [⟨E3_8, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (2 / 10), 2, (4, 0, 0), (0, 0, 0), 135⟩, ⟨(1 : ℚ) * (8 / 10), 3, (4, 0, 0), (0, 0, 0), 136⟩] := by norm_num [ps_nn8, E3_8]
  have r8 : 0 ≤ rval row_nn8 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 8 4 0 135 136 E3_8 (1) (by norm_num) row_nn8
      (fit3_sc 8 E3_8 fit3_8) (congrArg (entryRow (mom3 sc nt) W) hps8) (hps8 ▸ nn_ok8) wchk_0 wchk_135 wchk_136
  have hps9 : ps_nn9 = [⟨E3_8, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (2 / 10), 2, (4, 0, 0), (0, 0, 0), 135⟩, ⟨(-1 : ℚ) * (8 / 10), 3, (4, 0, 0), (0, 0, 0), 136⟩] := by norm_num [ps_nn9, E3_8]
  have r9 : 0 ≤ rval row_nn9 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 8 4 0 135 136 E3_8 (-1) (by norm_num) row_nn9
      (fit3_sc 8 E3_8 fit3_8) (congrArg (entryRow (mom3 sc nt) W) hps9) (hps9 ▸ nn_ok9) wchk_0 wchk_135 wchk_136
  have hps10 : ps_nn10 = [⟨E3_7, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (2 / 10), 2, (5, 0, 0), (0, 0, 0), 137⟩, ⟨(1 : ℚ) * (8 / 10), 3, (5, 0, 0), (0, 0, 0), 138⟩] := by norm_num [ps_nn10, E3_7]
  have r10 : 0 ≤ rval row_nn10 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 7 5 0 137 138 E3_7 (1) (by norm_num) row_nn10
      (fit3_sc 7 E3_7 fit3_7) (congrArg (entryRow (mom3 sc nt) W) hps10) (hps10 ▸ nn_ok10) wchk_0 wchk_137 wchk_138
  have hps11 : ps_nn11 = [⟨E3_7, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (2 / 10), 2, (5, 0, 0), (0, 0, 0), 137⟩, ⟨(-1 : ℚ) * (8 / 10), 3, (5, 0, 0), (0, 0, 0), 138⟩] := by norm_num [ps_nn11, E3_7]
  have r11 : 0 ≤ rval row_nn11 (ext (yv3 sc nt c)) :=
    forceB_nrm sc sc3 hr2 nt c H hst W ch3 7 5 0 137 138 E3_7 (-1) (by norm_num) row_nn11
      (fit3_sc 7 E3_7 fit3_7) (congrArg (entryRow (mom3 sc nt) W) hps11) (hps11 ▸ nn_ok11) wchk_0 wchk_137 wchk_138
  have hps12 : ps_nn12 = [⟨E3_12, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (3 / 10), 3, (0, 0, 0), (0, 0, 0), 139⟩, ⟨(1 : ℚ) * (7 / 10), 4, (0, 0, 0), (0, 0, 0), 140⟩] := by norm_num [ps_nn12, E3_12]
  have r12 : 0 ≤ rval row_nn12 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 12 0 0 139 140 E3_12 (1) (by norm_num) row_nn12
      (fit3_sc 12 E3_12 fit3_12) (congrArg (entryRow (mom3 sc nt) W) hps12) (hps12 ▸ nn_ok12) wchk_0 wchk_139 wchk_140
  have hps13 : ps_nn13 = [⟨E3_12, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (3 / 10), 3, (0, 0, 0), (0, 0, 0), 139⟩, ⟨(-1 : ℚ) * (7 / 10), 4, (0, 0, 0), (0, 0, 0), 140⟩] := by norm_num [ps_nn13, E3_12]
  have r13 : 0 ≤ rval row_nn13 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 12 0 0 139 140 E3_12 (-1) (by norm_num) row_nn13
      (fit3_sc 12 E3_12 fit3_12) (congrArg (entryRow (mom3 sc nt) W) hps13) (hps13 ▸ nn_ok13) wchk_0 wchk_139 wchk_140
  have hps14 : ps_nn14 = [⟨E3_11, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (3 / 10), 3, (0, 1, 0), (0, 0, 0), 141⟩, ⟨(1 : ℚ) * (7 / 10), 4, (1, 0, 0), (0, 0, 0), 142⟩] := by norm_num [ps_nn14, E3_11]
  have r14 : 0 ≤ rval row_nn14 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 11 1 0 141 142 E3_11 (1) (by norm_num) row_nn14
      (fit3_sc 11 E3_11 fit3_11) (congrArg (entryRow (mom3 sc nt) W) hps14) (hps14 ▸ nn_ok14) wchk_0 wchk_141 wchk_142
  have hps15 : ps_nn15 = [⟨E3_11, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (3 / 10), 3, (0, 1, 0), (0, 0, 0), 141⟩, ⟨(-1 : ℚ) * (7 / 10), 4, (1, 0, 0), (0, 0, 0), 142⟩] := by norm_num [ps_nn15, E3_11]
  have r15 : 0 ≤ rval row_nn15 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 11 1 0 141 142 E3_11 (-1) (by norm_num) row_nn15
      (fit3_sc 11 E3_11 fit3_11) (congrArg (entryRow (mom3 sc nt) W) hps15) (hps15 ▸ nn_ok15) wchk_0 wchk_141 wchk_142
  have hps16 : ps_nn16 = [⟨E3_10, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (3 / 10), 3, (0, 2, 0), (0, 0, 0), 143⟩, ⟨(1 : ℚ) * (7 / 10), 4, (2, 0, 0), (0, 0, 0), 144⟩] := by norm_num [ps_nn16, E3_10]
  have r16 : 0 ≤ rval row_nn16 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 10 2 0 143 144 E3_10 (1) (by norm_num) row_nn16
      (fit3_sc 10 E3_10 fit3_10) (congrArg (entryRow (mom3 sc nt) W) hps16) (hps16 ▸ nn_ok16) wchk_0 wchk_143 wchk_144
  have hps17 : ps_nn17 = [⟨E3_10, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (3 / 10), 3, (0, 2, 0), (0, 0, 0), 143⟩, ⟨(-1 : ℚ) * (7 / 10), 4, (2, 0, 0), (0, 0, 0), 144⟩] := by norm_num [ps_nn17, E3_10]
  have r17 : 0 ≤ rval row_nn17 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 10 2 0 143 144 E3_10 (-1) (by norm_num) row_nn17
      (fit3_sc 10 E3_10 fit3_10) (congrArg (entryRow (mom3 sc nt) W) hps17) (hps17 ▸ nn_ok17) wchk_0 wchk_143 wchk_144
  have hps18 : ps_nn18 = [⟨E3_9, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (3 / 10), 3, (0, 3, 0), (0, 0, 0), 145⟩, ⟨(1 : ℚ) * (7 / 10), 4, (3, 0, 0), (0, 0, 0), 146⟩] := by norm_num [ps_nn18, E3_9]
  have r18 : 0 ≤ rval row_nn18 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 9 3 0 145 146 E3_9 (1) (by norm_num) row_nn18
      (fit3_sc 9 E3_9 fit3_9) (congrArg (entryRow (mom3 sc nt) W) hps18) (hps18 ▸ nn_ok18) wchk_0 wchk_145 wchk_146
  have hps19 : ps_nn19 = [⟨E3_9, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (3 / 10), 3, (0, 3, 0), (0, 0, 0), 145⟩, ⟨(-1 : ℚ) * (7 / 10), 4, (3, 0, 0), (0, 0, 0), 146⟩] := by norm_num [ps_nn19, E3_9]
  have r19 : 0 ≤ rval row_nn19 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 9 3 0 145 146 E3_9 (-1) (by norm_num) row_nn19
      (fit3_sc 9 E3_9 fit3_9) (congrArg (entryRow (mom3 sc nt) W) hps19) (hps19 ▸ nn_ok19) wchk_0 wchk_145 wchk_146
  have hps20 : ps_nn20 = [⟨E3_8, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (3 / 10), 3, (0, 4, 0), (0, 0, 0), 147⟩, ⟨(1 : ℚ) * (7 / 10), 4, (4, 0, 0), (0, 0, 0), 148⟩] := by norm_num [ps_nn20, E3_8]
  have r20 : 0 ≤ rval row_nn20 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 8 4 0 147 148 E3_8 (1) (by norm_num) row_nn20
      (fit3_sc 8 E3_8 fit3_8) (congrArg (entryRow (mom3 sc nt) W) hps20) (hps20 ▸ nn_ok20) wchk_0 wchk_147 wchk_148
  have hps21 : ps_nn21 = [⟨E3_8, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (3 / 10), 3, (0, 4, 0), (0, 0, 0), 147⟩, ⟨(-1 : ℚ) * (7 / 10), 4, (4, 0, 0), (0, 0, 0), 148⟩] := by norm_num [ps_nn21, E3_8]
  have r21 : 0 ≤ rval row_nn21 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 8 4 0 147 148 E3_8 (-1) (by norm_num) row_nn21
      (fit3_sc 8 E3_8 fit3_8) (congrArg (entryRow (mom3 sc nt) W) hps21) (hps21 ▸ nn_ok21) wchk_0 wchk_147 wchk_148
  have hps22 : ps_nn22 = [⟨E3_7, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (3 / 10), 3, (0, 5, 0), (0, 0, 0), 149⟩, ⟨(1 : ℚ) * (7 / 10), 4, (5, 0, 0), (0, 0, 0), 150⟩] := by norm_num [ps_nn22, E3_7]
  have r22 : 0 ≤ rval row_nn22 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 7 5 0 149 150 E3_7 (1) (by norm_num) row_nn22
      (fit3_sc 7 E3_7 fit3_7) (congrArg (entryRow (mom3 sc nt) W) hps22) (hps22 ▸ nn_ok22) wchk_0 wchk_149 wchk_150
  have hps23 : ps_nn23 = [⟨E3_7, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (3 / 10), 3, (0, 5, 0), (0, 0, 0), 149⟩, ⟨(-1 : ℚ) * (7 / 10), 4, (5, 0, 0), (0, 0, 0), 150⟩] := by norm_num [ps_nn23, E3_7]
  have r23 : 0 ≤ rval row_nn23 (ext (yv3 sc nt c)) :=
    forceO_nrm sc sc3 hr2 nt c H hst W ch3 7 5 0 149 150 E3_7 (-1) (by norm_num) row_nn23
      (fit3_sc 7 E3_7 fit3_7) (congrArg (entryRow (mom3 sc nt) W) hps23) (hps23 ▸ nn_ok23) wchk_0 wchk_149 wchk_150
  have hps24 : ps_nn24 = [⟨E1_13, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(1 : ℚ) * (3 / 110), 2, (0, 0, 0), (0, 0, 0), 151⟩, ⟨(1 : ℚ) * (24 / 110), 3, (0, 0, 0), (0, 0, 0), 152⟩, ⟨(1 : ℚ) * (28 / 110), 4, (0, 0, 0), (0, 0, 0), 153⟩] := by norm_num [ps_nn24, E1_13]
  have r24 : 0 ≤ rval row_nn24 (ext (yv3 sc nt c)) :=
    balance_nrm sc sc3 hr2 nt c H hst W ch1 13 0 151 152 153 E1_13 (1) (by norm_num) row_nn24
      (fit1_sc 13 E1_13 fit1_13) (congrArg (entryRow (mom3 sc nt) W) hps24) (hps24 ▸ nn_ok24) wchk_0 wchk_151 wchk_152 wchk_153
  have hps25 : ps_nn25 = [⟨E1_13, 0, (0, 0, 0), (0, 0, 0), 0⟩, ⟨(-1 : ℚ) * (3 / 110), 2, (0, 0, 0), (0, 0, 0), 151⟩, ⟨(-1 : ℚ) * (24 / 110), 3, (0, 0, 0), (0, 0, 0), 152⟩, ⟨(-1 : ℚ) * (28 / 110), 4, (0, 0, 0), (0, 0, 0), 153⟩] := by norm_num [ps_nn25, E1_13]
  have r25 : 0 ≤ rval row_nn25 (ext (yv3 sc nt c)) :=
    balance_nrm sc sc3 hr2 nt c H hst W ch1 13 0 151 152 153 E1_13 (-1) (by norm_num) row_nn25
      (fit1_sc 13 E1_13 fit1_13) (congrArg (entryRow (mom3 sc nt) W) hps25) (hps25 ▸ nn_ok25) wchk_0 wchk_151 wchk_152 wchk_153
  have r26 : 0 ≤ rval row_nn26 (ext (yv3 sc nt c)) :=
    dirichlet_nrm sc sc3 hr2 nt c H hst W ch3 ch1 12 154 155 156 E3_12 E1_12 (1) (by norm_num) row_nn26
      (fit3_sc 12 E3_12 fit3_12) (fit1_sc 12 E1_12 fit1_12) rfl nn_ok26 wchk_154 wchk_155 wchk_156
  have r27 : 0 ≤ rval row_nn27 (ext (yv3 sc nt c)) :=
    dirichlet_nrm sc sc3 hr2 nt c H hst W ch3 ch1 12 157 158 159 E3_12 E1_12 (-1) (by norm_num) row_nn27
      (fit3_sc 12 E3_12 fit3_12) (fit1_sc 12 E1_12 fit1_12) rfl nn_ok27 wchk_157 wchk_158 wchk_159
  intro p hp
  have e : cert.nn = nnList := rfl
  rw [e] at hp
  simp only [nnList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27

theorem box_all (c : Cfg3) {s : ℝ} (H : Hyp3 sc c s) :
    ∀ j < cert.obj.length, |yv3 sc nt c j| ≤ (cert.lim.getD j 0 : ℝ) := by
  intro j hj
  have e1 : cert.obj = obj := rfl
  have hj' : j < 5 * sc.BLK + 4 * TBLK nt := by rw [e1, obj, List.length_map, List.length_range] at hj; exact hj
  have e2 : cert.lim = lim := rfl
  rw [e2, lim, Thomson.StarInst7.getD_map_range _ _ _ hj']
  exact box3 sc sc3 nt c H limT lim1 hw_box j hj'

theorem mainW (c : Cfg3) (s : ℝ) (lam : Fin 3 → ℝ)
    (hst : Thomson.Stationary (pts3 c))
    (hy : dot3 c.y c.y = 1) (hb : ∀ a, dot3 (c.b a) (c.b a) = 1) (ho : ∀ m, dot3 (c.o m) (c.o m) = 1)
    (hsB : ∀ a, dot3 c.y (c.b a) = s)
    (hs1 : ((619093 / 1000000 : ℚ) : ℝ) ≤ s) (hs2 : s ≤ ((6225151 / 10000000 : ℚ) : ℝ))
    (hout : ∀ m, dot3 c.y (c.o m) ≤ s)
    (hbb : ∀ a a', a' ≠ a → dot3 (c.b a) (c.b a') ≤ ((283449 / 500000 : ℚ) : ℝ))
    (hbo : ∀ a m, dot3 (c.b a) (c.o m) ≤ ((283449 / 500000 : ℚ) : ℝ))
    (hoo : ∀ m m', m' ≠ m → dot3 (c.o m) (c.o m') ≤ ((283449 / 500000 : ℚ) : ℝ))
    (hlam0 : ∀ a, 0 ≤ lam a) (hlam1 : ∑ a : Fin 3, lam a = 1)
    (hcomb : ∀ k : Fin 3, ∑ a : Fin 3, lam a * c.b a k = s * c.y k) :
    (40596624728557 / 1000000000000 : ℝ) ≤
      (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then 1 / chd (c.b a) (c.b a') else 0) / 2 +
      (∑ a : Fin 3, ∑ m : Fin 8, 1 / chd (c.b a) (c.o m)) +
      (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then 1 / chd (c.o m) (c.o m') else 0) / 2 := by
  have H := hyp_of3 sc c s _ _ _ cst0 cst1 cst2 cst3 cst4 (by norm_num) (by norm_num)
    hy hb ho hsB hs1 hs2 hout hbb hbo hoo
  have hB := bound_of_cert cert cert_ok (yv3 sc nt c) (psd_all c H lam hs1 hs2 hlam0 hlam1 hcomb) (nn_all c H hst) (box_all c H)
  have e1 : cert.obj = obj := rfl
  rw [e1, obj, obj_eval3, claim_eq, energy3] at hB
  push_cast at hB; exact hB

end Thomson.CapW0
