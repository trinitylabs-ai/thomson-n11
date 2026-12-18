import Mesh172LRaP1
namespace Thomson.Graph18.Joined.Deg.G172RLa
open Thomson.Graph18.Joined.Deg.G172LRa
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
open Thomson.Price13.Poly Thomson.Graph18.Fixed Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 28000
theorem floor (p : Configuration 11) (hp : physical p mesh) (h2_4 : dot (p 2) (p 4) ≤ ((366259168317705:ℤ):ℝ)/(2251799813685248:ℤ)) (h7_8 : ((2930073346541637:ℤ):ℝ)/(18014398509481984:ℤ) ≤ dot (p 7) (p 8)) : (22103331:ℝ) ≤ net p := by
  have allturn (i : Idx) : turn p mesh i = 2*π :=
    Turn18.angle_sum_list hp (by decide +kernel) (by decide +kernel) i
  have t0 := allturn 0
  change (ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 4 + (ang p 0 3 4 + 0)))) = 2*π at t0
  simp only [add_zero] at t0
  have t1 := allturn 1
  change (ang p 1 2 0 + (ang p 1 3 0 + (ang p 1 2 5 + (ang p 1 3 5 + 0)))) = 2*π at t1
  simp only [ang_comm p,add_zero] at t1
  have t2 := allturn 2
  change (ang p 2 0 1 + (ang p 2 4 0 + (ang p 2 5 1 + (ang p 2 4 6 + (ang p 2 5 6 + 0))))) = 2*π at t2
  simp only [ang_comm p,add_zero] at t2
  have t3 := allturn 3
  change (ang p 3 0 1 + (ang p 3 4 0 + (ang p 3 5 1 + (ang p 3 4 7 + (ang p 3 5 8 + (ang p 3 7 8 + 0)))))) = 2*π at t3
  simp only [ang_comm p,add_zero] at t3
  have t4 := allturn 4
  change (ang p 4 0 2 + (ang p 4 0 3 + (ang p 4 6 2 + (ang p 4 7 3 + (ang p 4 6 7 + 0))))) = 2*π at t4
  simp only [ang_comm p,add_zero] at t4
  have t5 := allturn 5
  change (ang p 5 1 2 + (ang p 5 1 3 + (ang p 5 6 2 + (ang p 5 8 3 + (ang p 5 6 9 + (ang p 5 8 9 + 0)))))) = 2*π at t5
  simp only [ang_comm p,add_zero] at t5
  have t6 := allturn 6
  change (ang p 6 2 4 + (ang p 6 2 5 + (ang p 6 7 4 + (ang p 6 9 5 + (ang p 6 7 10 + (ang p 6 9 10 + 0)))))) = 2*π at t6
  simp only [ang_comm p,add_zero] at t6
  have t7 := allturn 7
  change (ang p 7 3 4 + (ang p 7 8 3 + (ang p 7 4 6 + (ang p 7 10 6 + (ang p 7 8 10 + 0))))) = 2*π at t7
  simp only [ang_comm p,add_zero] at t7
  have t8 := allturn 8
  change (ang p 8 3 5 + (ang p 8 3 7 + (ang p 8 9 5 + (ang p 8 10 7 + (ang p 8 9 10 + 0))))) = 2*π at t8
  simp only [ang_comm p,add_zero] at t8
  have t9 := allturn 9
  change (ang p 9 5 6 + (ang p 9 5 8 + (ang p 9 10 6 + (ang p 9 10 8 + 0)))) = 2*π at t9
  simp only [ang_comm p,add_zero] at t9
  have t10 := allturn 10
  change (ang p 10 6 7 + (ang p 10 6 9 + (ang p 10 7 8 + (ang p 10 8 9 + 0)))) = 2*π at t10
  simp only [add_zero] at t10
  have e5_6 := Bend.joint hp (f:=(2,5,6)) (g:=(5,6,9)) (a:=5) (b:=6) (c:=2) (d:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e5_6
  have e6_7 := Bend.joint hp (f:=(4,6,7)) (g:=(6,7,10)) (a:=6) (b:=7) (c:=4) (d:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e6_7
  have q_17 := Joined.Fine.face hp (i:=10) (j:=9) (k:=8) (by unfold tri; decide) pass0 rfl
    v1_full v1_full v0_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 9) (p 8), dot_comm' (p 10) (p 8), dot_comm' (p 10) (p 9)] at q_17
  norm_num [pr0,ang_comm p] at q_17
  have q_15 := Joined.Fine.face hp (i:=10) (j:=9) (k:=6) (by unfold tri; decide) pass1 rfl
    v2_full v2_full v0_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 9) (p 6), dot_comm' (p 10) (p 6), dot_comm' (p 10) (p 9)] at q_15
  norm_num [pr1,ang_comm p] at q_15
  have q_16 := Joined.Fine.face hp (i:=10) (j:=8) (k:=7) (by unfold tri; decide) pass2 rfl
    v3_b768101147355810889728 v1_full v1_full (EdgePrice.lower (a:=2930073346541637) (b:=18014398509481984) (by norm_num) (by rw [dot_comm' (p 8) (p 7)]; exact h7_8)) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 8) (p 7), dot_comm' (p 10) (p 7), dot_comm' (p 10) (p 8)] at q_16
  norm_num [pr2,ang_comm p] at q_16
  have q_14 := Joined.Fine.face hp (i:=10) (j:=6) (k:=7) (by unfold tri; decide) pass3 rfl
    v4_full v1_full v2_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 10) (p 7), dot_comm' (p 10) (p 6)] at q_14
  norm_num [pr3,ang_comm p] at q_14
  have q_13 := Joined.Fine.face hp (i:=9) (j:=8) (k:=5) (by unfold tri; decide) pass4 rfl
    v4_full v2_full v1_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 8) (p 5), dot_comm' (p 9) (p 5), dot_comm' (p 9) (p 8)] at q_13
  norm_num [pr4,ang_comm p] at q_13
  have q_12 := Joined.Fine.face hp (i:=9) (j:=6) (k:=5) (by unfold tri; decide) pass5 rfl
    v5_full v2_full v2_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 6) (p 5), dot_comm' (p 9) (p 5), dot_comm' (p 9) (p 6)] at q_12
  norm_num [pr5,ang_comm p] at q_12
  have q_10 := Joined.Fine.face hp (i:=8) (j:=7) (k:=3) (by unfold tri; decide) pass6 rfl
    v4_full v4_full v3_b768101147355810889728 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.lower (a:=2930073346541637) (b:=18014398509481984) (by norm_num) (by rw [dot_comm' (p 8) (p 7)]; exact h7_8))
  rw [dot_comm' (p 7) (p 3), dot_comm' (p 8) (p 3), dot_comm' (p 8) (p 7)] at q_10
  norm_num [pr6,ang_comm p] at q_10
  have q_9 := Joined.Fine.face hp (i:=8) (j:=5) (k:=3) (by unfold tri; decide) pass7 rfl
    v5_full v4_full v4_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 5) (p 3), dot_comm' (p 8) (p 3), dot_comm' (p 8) (p 5)] at q_9
  norm_num [pr7,ang_comm p] at q_9
  have q_11 := Joined.Fine.face hp (i:=6) (j:=7) (k:=4) (by unfold tri; decide) pass8 rfl
    v3_full v4_full v4_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 7) (p 4), dot_comm' (p 6) (p 4)] at q_11
  norm_num [pr8,ang_comm p] at q_11
  have q_7 := Joined.Fine.face hp (i:=6) (j:=5) (k:=2) (by unfold tri; decide) pass9 rfl
    v4_full v4_full v5_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 5) (p 2), dot_comm' (p 6) (p 2), dot_comm' (p 6) (p 5)] at q_7
  norm_num [pr9,ang_comm p] at q_7
  have q_6 := Joined.Fine.face hp (i:=6) (j:=4) (k:=2) (by unfold tri; decide) pass10 rfl
    v3_a768101147355811676160 v4_full v4_full (EdgePrice.upper (a:=366259168317705) (b:=2251799813685248) (by norm_num) (by rw [dot_comm' (p 4) (p 2)]; exact h2_4)) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 4) (p 2), dot_comm' (p 6) (p 2), dot_comm' (p 6) (p 4)] at q_6
  norm_num [pr10,ang_comm p] at q_6
  have q_8 := Joined.Fine.face hp (i:=7) (j:=3) (k:=4) (by unfold tri; decide) pass11 rfl
    v4_full v3_full v4_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 7) (p 4), dot_comm' (p 7) (p 3)] at q_8
  norm_num [pr11,ang_comm p] at q_8
  have q_5 := Joined.Fine.face hp (i:=5) (j:=3) (k:=1) (by unfold tri; decide) pass12 rfl
    v2_full v2_full v5_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 3) (p 1), dot_comm' (p 5) (p 1), dot_comm' (p 5) (p 3)] at q_5
  norm_num [pr12,ang_comm p] at q_5
  have q_4 := Joined.Fine.face hp (i:=5) (j:=2) (k:=1) (by unfold tri; decide) pass13 rfl
    v1_full v2_full v4_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 2) (p 1), dot_comm' (p 5) (p 1), dot_comm' (p 5) (p 2)] at q_4
  norm_num [pr13,ang_comm p] at q_4
  have q_3 := Joined.Fine.face hp (i:=3) (j:=4) (k:=0) (by unfold tri; decide) pass14 rfl
    v1_full v2_full v4_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 4) (p 0), dot_comm' (p 3) (p 0)] at q_3
  norm_num [pr14,ang_comm p] at q_3
  have q_1 := Joined.Fine.face hp (i:=3) (j:=1) (k:=0) (by unfold tri; decide) pass15 rfl
    v0_full v2_full v2_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 1) (p 0), dot_comm' (p 3) (p 0), dot_comm' (p 3) (p 1)] at q_1
  norm_num [pr15,ang_comm p] at q_1
  have q_2 := Joined.Fine.face hp (i:=4) (j:=2) (k:=0) (by unfold tri; decide) pass16 rfl
    v1_full v1_full v3_a768101147355811676160 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.upper (a:=366259168317705) (b:=2251799813685248) (by norm_num) (by rw [dot_comm' (p 4) (p 2)]; exact h2_4))
  rw [dot_comm' (p 2) (p 0), dot_comm' (p 4) (p 0), dot_comm' (p 4) (p 2)] at q_2
  norm_num [pr16,ang_comm p] at q_2
  have q_0 := Joined.Fine.face hp (i:=2) (j:=1) (k:=0) (by unfold tri; decide) pass17 rfl
    v0_full v1_full v1_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 1) (p 0), dot_comm' (p 2) (p 0), dot_comm' (p 2) (p 1)] at q_0
  norm_num [pr17,ang_comm p] at q_0
  have total_charge : (27314957:ℝ) ≤ (829456)*(2*π) + net p := by
    unfold net
    linear_combination q_17 +
      q_15 +
      q_16 +
      q_14 +
      q_13 +
      q_12 +
      q_10 +
      q_9 +
      q_11 +
      q_7 +
      q_6 +
      q_8 +
      q_5 +
      q_4 +
      q_3 +
      q_1 +
      q_2 +
      q_0 +
      (35439) * t0 +
      (31333) * t1 +
      (82273) * t2 +
      (127517) * t3 +
      (94871) * t4 +
      (100538) * t5 +
      (133243) * t6 +
      (113195) * t7 +
      (94194) * t8 +
      (10952) * t9 +
      (5901) * t10 +
      10468 * e5_6 +
      19008 * e6_7
  linarith only [total_charge,Real.pi_lt_d20]
theorem strong (p : Configuration 11) (hp : physical p mesh) (h2_4 : dot (p 2) (p 4) ≤ ((366259168317705:ℤ):ℝ)/(2251799813685248:ℤ)) (h7_8 : ((2930073346541637:ℤ):ℝ)/(18014398509481984:ℤ) ≤ dot (p 7) (p 8)) :
    comparisonU < energy p := by
  apply physical_bound hp.1 credited
  rw [balance]
  norm_num
  linarith only [floor p hp h2_4 h7_8,total_out p hp]
#print axioms strong
end Thomson.Graph18.Joined.Deg.G172RLa
