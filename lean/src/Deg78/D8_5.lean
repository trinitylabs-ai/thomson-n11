import Deg78.D8_4

namespace Thomson.Exact8S
open Thomson.Sem Thomson.Star Thomson.DualCert Thomson.StarInst
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ang_ok : (partsOK sc.supp W angP && arow == entryRow sc.mom W angP) = true := by decide +kernel
theorem lim1_ok : 1 ≤ limT := by decide +kernel
theorem limw_ok : ∀ g < 8, 0 < (sc.cst g).2.2.2 ∧ 0 < (sc.cst g).2.2.1 - (sc.cst g).2.2.2 ∧
    1 / ((sc.cst g).2.2.1 - (sc.cst g).2.2.2) ≤ limT := by decide +kernel

theorem psd_all (s : Star8) (h : Hyp8 sc s c2 cvxD angT angK) :
    ∀ b ∈ cert.psd, PSDn (Mf b (loc b (ext (yv sc s)))) b.n := by
  obtain ⟨A, hA, hρ⟩ := exists_frame s.P h.uP
  have p0 : PSDn (Mf b0 (loc b0 (ext (yv sc s)))) b0.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 0 _ _ (-1) blk0_ok (by norm_num) wE1_0 (by norm_num) (h.sh 0 (by norm_num))
  have p1 : PSDn (Mf b1 (loc b1 (ext (yv sc s)))) b1.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 0 _ _ (1) blk1_ok (by norm_num) wE2_0 (by norm_num) (h.sh 0 (by norm_num))
  have p2 : PSDn (Mf b2 (loc b2 (ext (yv sc s)))) b2.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 1 _ _ (-1) blk2_ok (by norm_num) wE1_0 (by norm_num) (h.sh 1 (by norm_num))
  have p3 : PSDn (Mf b3 (loc b3 (ext (yv sc s)))) b3.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 1 _ _ (1) blk3_ok (by norm_num) wE2_0 (by norm_num) (h.sh 1 (by norm_num))
  have p4 : PSDn (Mf b4 (loc b4 (ext (yv sc s)))) b4.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 2 _ _ (-1) blk4_ok (by norm_num) wE1_0 (by norm_num) (h.sh 2 (by norm_num))
  have p5 : PSDn (Mf b5 (loc b5 (ext (yv sc s)))) b5.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 2 _ _ (1) blk5_ok (by norm_num) wE2_0 (by norm_num) (h.sh 2 (by norm_num))
  have p6 : PSDn (Mf b6 (loc b6 (ext (yv sc s)))) b6.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 3 _ _ (-1) blk6_ok (by norm_num) wE1_0 (by norm_num) (h.sh 3 (by norm_num))
  have p7 : PSDn (Mf b7 (loc b7 (ext (yv sc s)))) b7.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 3 _ _ (1) blk7_ok (by norm_num) wE2_0 (by norm_num) (h.sh 3 (by norm_num))
  have p8 : PSDn (Mf b8 (loc b8 (ext (yv sc s)))) b8.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 4 _ _ (-1) blk8_ok (by norm_num) wE1_0 (by norm_num) (h.sh 4 (by norm_num))
  have p9 : PSDn (Mf b9 (loc b9 (ext (yv sc s)))) b9.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 4 _ _ (1) blk9_ok (by norm_num) wE2_0 (by norm_num) (h.sh 4 (by norm_num))
  have p10 : PSDn (Mf b10 (loc b10 (ext (yv sc s)))) b10.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 5 _ _ (-1) blk10_ok (by norm_num) wE1_0 (by norm_num) (h.sh 5 (by norm_num))
  have p11 : PSDn (Mf b11 (loc b11 (ext (yv sc s)))) b11.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 5 _ _ (1) blk11_ok (by norm_num) wE2_0 (by norm_num) (h.sh 5 (by norm_num))
  have p12 : PSDn (Mf b12 (loc b12 (ext (yv sc s)))) b12.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 6 _ _ (-1) blk12_ok (by norm_num) wE1_0 (by norm_num) (h.sh 6 (by norm_num))
  have p13 : PSDn (Mf b13 (loc b13 (ext (yv sc s)))) b13.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 6 _ _ (1) blk13_ok (by norm_num) wE2_0 (by norm_num) (h.sh 6 (by norm_num))
  have p14 : PSDn (Mf b14 (loc b14 (ext (yv sc s)))) b14.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 7 _ _ (-1) blk14_ok (by norm_num) wE1_0 (by norm_num) (h.sh 7 (by norm_num))
  have p15 : PSDn (Mf b15 (loc b15 (ext (yv sc s)))) b15.n := by
    rw [Mf_loc]
    exact chord_psd8 sc sc8 s h.good W _ _ _ 7 _ _ (1) blk15_ok (by norm_num) wE2_0 (by norm_num) (h.sh 7 (by norm_num))
  have p16 : PSDn (Mf b16 (loc b16 (ext (yv sc s)))) b16.n := by
    rw [Mf_loc]
    exact mass_psd8 sc sc8 s h.good W _ _ _ 2 _ _ blk16_ok (by norm_num) wE0_0
  have p17 : PSDn (Mf b17 (loc b17 (ext (yv sc s)))) b17.n := by
    rw [Mf_loc]
    exact face_psd8 sc sc8 s h.good W _ _ _ _ _ c2 blk17_ok wE6_0 (fun q hq => h.face q hq)
  have p18 : PSDn (Mf b18 (loc b18 (ext (yv sc s)))) b18.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd1 (0) blk18_ok (by decide +kernel) wE7_0 (by norm_num) h.uC1 (h.turn 0 (by decide +kernel))
  have p19 : PSDn (Mf b19 (loc b19 (ext (yv sc s)))) b19.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd1 (-1) blk19_ok (by decide +kernel) wE8_0 (by norm_num) h.uC1 (h.turn 0 (by decide +kernel))
  have p20 : PSDn (Mf b20 (loc b20 (ext (yv sc s)))) b20.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd1 (1) blk20_ok (by decide +kernel) wE9_0 (by norm_num) h.uC1 (h.turn 0 (by decide +kernel))
  have p21 : PSDn (Mf b21 (loc b21 (ext (yv sc s)))) b21.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd2 (0) blk21_ok (by decide +kernel) wE10_0 (by norm_num) h.uC1 (h.turn 1 (by decide +kernel))
  have p22 : PSDn (Mf b22 (loc b22 (ext (yv sc s)))) b22.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd2 (-1) blk22_ok (by decide +kernel) wE11_0 (by norm_num) h.uC1 (h.turn 1 (by decide +kernel))
  have p23 : PSDn (Mf b23 (loc b23 (ext (yv sc s)))) b23.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd2 (1) blk23_ok (by decide +kernel) wE12_0 (by norm_num) h.uC1 (h.turn 1 (by decide +kernel))
  have p24 : PSDn (Mf b24 (loc b24 (ext (yv sc s)))) b24.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd3 (0) blk24_ok (by decide +kernel) wE13_0 (by norm_num) h.uC1 (h.turn 2 (by decide +kernel))
  have p25 : PSDn (Mf b25 (loc b25 (ext (yv sc s)))) b25.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd3 (-1) blk25_ok (by decide +kernel) wE14_0 (by norm_num) h.uC1 (h.turn 2 (by decide +kernel))
  have p26 : PSDn (Mf b26 (loc b26 (ext (yv sc s)))) b26.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd3 (1) blk26_ok (by decide +kernel) wE15_0 (by norm_num) h.uC1 (h.turn 2 (by decide +kernel))
  have p27 : PSDn (Mf b27 (loc b27 (ext (yv sc s)))) b27.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd4 (0) blk27_ok (by decide +kernel) wE16_0 (by norm_num) h.uC1 (h.turn 3 (by decide +kernel))
  have p28 : PSDn (Mf b28 (loc b28 (ext (yv sc s)))) b28.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd4 (-1) blk28_ok (by decide +kernel) wE17_0 (by norm_num) h.uC1 (h.turn 3 (by decide +kernel))
  have p29 : PSDn (Mf b29 (loc b29 (ext (yv sc s)))) b29.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd4 (1) blk29_ok (by decide +kernel) wE18_0 (by norm_num) h.uC1 (h.turn 3 (by decide +kernel))
  have p30 : PSDn (Mf b30 (loc b30 (ext (yv sc s)))) b30.n := by
    rw [Mf_loc]
    exact cvx_psd8' sc sc8 s h.good W _ _ _ _ _ cvd5 (0) blk30_ok (by decide +kernel) wE19_0 (by norm_num) h.uC1 (h.turn 4 (by decide +kernel))
  have p31 : PSDn (Mf b31 (loc b31 (ext (yv sc s)))) b31.n := by
    rw [Mf_loc]
    exact mass_psd8 sc sc8 s h.good W _ _ _ 3 _ _ blk31_ok (by norm_num) wE0_0
  have p32 : PSDn (Mf b32 (loc b32 (ext (yv sc s)))) b32.n := by
    rw [Mf_loc]
    exact mass_psd8 sc sc8 s h.good W _ _ _ 4 _ _ blk32_ok (by norm_num) wE0_0
  have p33 : PSDn (Mf b33 (loc b33 (ext (yv sc s)))) b33.n := by
    rw [Mf_loc]
    exact mass_psd8 sc sc8 s h.good W _ _ _ 5 _ _ blk33_ok (by norm_num) wE0_0
  have p34 : PSDn (Mf b34 (loc b34 (ext (yv sc s)))) b34.n := by
    rw [Mf_loc]
    exact mass_psd8 sc sc8 s h.good W _ _ _ 6 _ _ blk34_ok (by norm_num) wE0_0
  have p35 : PSDn (Mf b35 (loc b35 (ext (yv sc s)))) b35.n := by
    rw [Mf_loc]
    exact mass_psd8 sc sc8 s h.good W _ _ _ 7 _ _ blk35_ok (by norm_num) wE0_0
  have p36 : PSDn (Mf b36 (loc b36 (ext (yv sc s)))) b36.n := by
    rw [Mf_loc]
    exact coll_psd8 sc sc8 s h.good A h.uP hA h.uC h.uO hρ 0 4 _ W _ _ 0 0 0 0 0 [0, 0, 0, 0]
      wE0_0 wE0_2 wE0_7 wE0_1 wE0_3 wE0_4 wE0_5
      wE0_6 wE0_8 _ blk36_ok (fun j hj i hi => genP_get _ _ j i hj hi)
  have p37 : PSDn (Mf b37 (loc b37 (ext (yv sc s)))) b37.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 0 cv1 0 [0, 0, 0, 0] _ blk37_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE0_2 wE0_1 wE0_3 wE0_4 wE0_5 Ld1 ld1_ok ldn1_ok
  have p38 : PSDn (Mf b38 (loc b38 (ext (yv sc s)))) b38.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 0 cv2 0 [0, 0, 0, 0] _ blk38_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE0_2 wE0_1 wE0_3 wE0_4 wE0_5 Ld2 ld2_ok ldn2_ok
  have p39 : PSDn (Mf b39 (loc b39 (ext (yv sc s)))) b39.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 0 cv3 0 [0, 0, 0, 0] _ blk39_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE0_2 wE0_1 wE0_3 wE0_4 wE0_5 Ld3 ld3_ok ldn3_ok
  have p40 : PSDn (Mf b40 (loc b40 (ext (yv sc s)))) b40.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 0 cv4 0 [0, 0, 0, 0] _ blk40_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE0_2 wE0_1 wE0_3 wE0_4 wE0_5 Ld4 ld4_ok ldn4_ok
  have p41 : PSDn (Mf b41 (loc b41 (ext (yv sc s)))) b41.n := by
    rw [Mf_loc]
    exact coll_psd8 sc sc8 s h.good A h.uP hA h.uC h.uO hρ 1 3 _ W _ _ 0 20 29 26 32 [3, 23, 23, 23]
      wE0_0 wE20_0 wE29_0 wE3_0 wE23_0 wE23_1 wE23_2
      wE26_0 wE32_0 _ blk41_ok (fun j hj i hi => genP_get _ _ j i hj hi)
  have p42 : PSDn (Mf b42 (loc b42 (ext (yv sc s)))) b42.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 1 cv1 20 [3, 23, 23, 23] _ blk42_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE20_0 wE3_0 wE23_0 wE23_1 wE23_2 Ld1 ld1_ok ldn1_ok
  have p43 : PSDn (Mf b43 (loc b43 (ext (yv sc s)))) b43.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 1 cv2 20 [3, 23, 23, 23] _ blk43_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE20_0 wE3_0 wE23_0 wE23_1 wE23_2 Ld2 ld2_ok ldn2_ok
  have p44 : PSDn (Mf b44 (loc b44 (ext (yv sc s)))) b44.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 1 cv3 20 [3, 23, 23, 23] _ blk44_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE20_0 wE3_0 wE23_0 wE23_1 wE23_2 Ld3 ld3_ok ldn3_ok
  have p45 : PSDn (Mf b45 (loc b45 (ext (yv sc s)))) b45.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 1 cv4 20 [3, 23, 23, 23] _ blk45_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE20_0 wE3_0 wE23_0 wE23_1 wE23_2 Ld4 ld4_ok ldn4_ok
  have p46 : PSDn (Mf b46 (loc b46 (ext (yv sc s)))) b46.n := by
    rw [Mf_loc]
    exact coll_psd8 sc sc8 s h.good A h.uP hA h.uC h.uO hρ 2 2 _ W _ _ 0 21 30 27 33 [4, 24, 24, 24]
      wE0_0 wE21_0 wE30_0 wE4_0 wE24_0 wE24_1 wE24_2
      wE27_0 wE33_0 _ blk46_ok (fun j hj i hi => genP_get _ _ j i hj hi)
  have p47 : PSDn (Mf b47 (loc b47 (ext (yv sc s)))) b47.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 2 cv1 21 [4, 24, 24, 24] _ blk47_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE21_0 wE4_0 wE24_0 wE24_1 wE24_2 Ld1 ld1_ok ldn1_ok
  have p48 : PSDn (Mf b48 (loc b48 (ext (yv sc s)))) b48.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 2 cv2 21 [4, 24, 24, 24] _ blk48_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE21_0 wE4_0 wE24_0 wE24_1 wE24_2 Ld2 ld2_ok ldn2_ok
  have p49 : PSDn (Mf b49 (loc b49 (ext (yv sc s)))) b49.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 2 cv3 21 [4, 24, 24, 24] _ blk49_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE21_0 wE4_0 wE24_0 wE24_1 wE24_2 Ld3 ld3_ok ldn3_ok
  have p50 : PSDn (Mf b50 (loc b50 (ext (yv sc s)))) b50.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 2 cv4 21 [4, 24, 24, 24] _ blk50_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE21_0 wE4_0 wE24_0 wE24_1 wE24_2 Ld4 ld4_ok ldn4_ok
  have p51 : PSDn (Mf b51 (loc b51 (ext (yv sc s)))) b51.n := by
    rw [Mf_loc]
    exact coll_psd8 sc sc8 s h.good A h.uP hA h.uC h.uO hρ 3 1 _ W _ _ 0 22 31 28 34 [5, 25, 25, 25]
      wE0_0 wE22_0 wE31_0 wE5_0 wE25_0 wE25_1 wE25_2
      wE28_0 wE34_0 _ blk51_ok (fun j hj i hi => genP_get _ _ j i hj hi)
  have p52 : PSDn (Mf b52 (loc b52 (ext (yv sc s)))) b52.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 3 cv1 22 [5, 25, 25, 25] _ blk52_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE22_0 wE5_0 wE25_0 wE25_1 wE25_2 Ld1 ld1_ok ldn1_ok
  have p53 : PSDn (Mf b53 (loc b53 (ext (yv sc s)))) b53.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 3 cv2 22 [5, 25, 25, 25] _ blk53_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE22_0 wE5_0 wE25_0 wE25_1 wE25_2 Ld2 ld2_ok ldn2_ok
  have p54 : PSDn (Mf b54 (loc b54 (ext (yv sc s)))) b54.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 3 cv3 22 [5, 25, 25, 25] _ blk54_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE22_0 wE5_0 wE25_0 wE25_1 wE25_2 Ld3 ld3_ok ldn3_ok
  have p55 : PSDn (Mf b55 (loc b55 (ext (yv sc s)))) b55.n := by
    rw [Mf_loc]
    exact freq_psd8 sc sc8 s h.good h.uP h.uC A hA hρ W _ _ _ 3 cv4 22 [5, 25, 25, 25] _ blk55_ok
      (fun j hj i hi => genP_get _ _ j i hj hi) wE22_0 wE5_0 wE25_0 wE25_1 wE25_2 Ld4 ld4_ok ldn4_ok
  exact allPSD_cons p0 (allPSD_cons p1 (allPSD_cons p2 (allPSD_cons p3 (allPSD_cons p4 (allPSD_cons p5 (allPSD_cons p6 (allPSD_cons p7 (allPSD_cons p8 (allPSD_cons p9 (allPSD_cons p10 (allPSD_cons p11 (allPSD_cons p12 (allPSD_cons p13 (allPSD_cons p14 (allPSD_cons p15 (allPSD_cons p16 (allPSD_cons p17 (allPSD_cons p18 (allPSD_cons p19 (allPSD_cons p20 (allPSD_cons p21 (allPSD_cons p22 (allPSD_cons p23 (allPSD_cons p24 (allPSD_cons p25 (allPSD_cons p26 (allPSD_cons p27 (allPSD_cons p28 (allPSD_cons p29 (allPSD_cons p30 (allPSD_cons p31 (allPSD_cons p32 (allPSD_cons p33 (allPSD_cons p34 (allPSD_cons p35 (allPSD_cons p36 (allPSD_cons p37 (allPSD_cons p38 (allPSD_cons p39 (allPSD_cons p40 (allPSD_cons p41 (allPSD_cons p42 (allPSD_cons p43 (allPSD_cons p44 (allPSD_cons p45 (allPSD_cons p46 (allPSD_cons p47 (allPSD_cons p48 (allPSD_cons p49 (allPSD_cons p50 (allPSD_cons p51 (allPSD_cons p52 (allPSD_cons p53 (allPSD_cons p54 (allPSD_cons p55 (fun _ hb => absurd hb (by simp)))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem nn_all (s : Star8) (h : Hyp8 sc s c2 cvxD angT angK) :
    ∀ p ∈ cert.nn, 0 ≤ rval p.2 (ext (yv sc s)) := by
  intro p hp
  have e : cert.nn = [(mkRat 615407446024571 281474976710656, arow)] := rfl
  rw [e, List.mem_singleton] at hp
  subst hp
  exact angle_nn8 sc sc8 s h.good W angK 0 35 angT arow wE0_0 wE35_0 ang_ok h.ang

theorem box_all (s : Star8) (h : Hyp8 sc s c2 cvxD angT angK) :
    ∀ j < cert.obj.length, |yv sc s j| ≤ (cert.lim.getD j 0 : ℝ) := by
  intro j hj
  have hj' : j < 8 * sc.BLK := by
    have e : cert.obj = objL sc cnt := rfl
    rw [e, objL_len] at hj; exact hj
  have e : cert.lim = limL sc limT := rfl
  rw [e, limL, getD_map_range _ _ _ hj']
  exact box8 sc sc8 s h.good limT lim1_ok limw_ok h.sh h.crd j hj'

theorem claim_eq : cert.claim = mkRat 40601898508190617 1000000000000000 := rfl

/-- **Degree-8 star bound.** Under the geometric hypotheses `Hyp8` (sample ranges, unit vectors,
face height, convex turns, angle sum) the star energy is at least the certified claim. -/
theorem main8 (s : Star8) (h : Hyp8 sc s c2 cvxD angT angK) : (cert.claim : ℝ) ≤ starE s cnt := by
  have hb := bound_of_cert cert cert_ok (yv sc s) (psd_all s h) (nn_all s h) (box_all s h)
  have e : cert.obj = objL sc cnt := rfl
  rw [e, obj_star] at hb
  exact hb

theorem rng_ok : ∀ g < 8, rngOK sc g := by unfold rngOK; decide +kernel

/-- **Degree-8 star bound from dot ranges.** `Geo8`: unit vectors, distinct samples, every sample dot in
its type interval `[c - r, c + r]`, face height, convex turns, angle-type row. -/
theorem main8g (s : Star8) (h : Geo8 sc s c2 cvxD angT angK) : (cert.claim : ℝ) ≤ starE s cnt :=
  main8 s (hyp_of_geo sc s c2 cvxD angT angK rng_ok h)

theorem cnt_eq : cnt = cnt8 := by decide +kernel

/-- **Degree-8 star bound, energy form.** The pair energy of the eleven points P, link, outside sites. -/
theorem main8e (s : Star8) (h : Geo8 sc s c2 cvxD angT angK) :
    (cert.claim : ℝ) ≤ pairE (pts8 s) := by
  have hm := main8g s h
  rwa [cnt_eq, starE_pairs] at hm


end Thomson.Exact8S
