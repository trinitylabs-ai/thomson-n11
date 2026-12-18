import Pass486LLFace0
import Pass486LLFace1
import Pass486LLFace2
import Pass486LLFace3
import Pass486LLFace4
import Pass486LLFace5
import Pass486LLFace6
import Polar486LLPart1
import Polar486LLPart2
import Polar486LLPart3
namespace Thomson.Graph18.Joined.Deg.G486LLp

open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
open Thomson.Price13.Poly Thomson.Graph18.Fixed Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 28000
theorem floor (p : Configuration 11) (hp : physical p mesh) (h3_5 : dot (p 3) (p 5) ≤ ((1540006201584619:ℤ):ℝ)/(9007199254740992:ℤ)) (h5_10 : dot (p 5) (p 10) ≤ ((1540006201584619:ℤ):ℝ)/(9007199254740992:ℤ)) : (22117090:ℝ) ≤ net p := by
  have allturn (i : Idx) : turn p mesh i = 2*π :=
    Turn18.angle_sum_list hp (by decide +kernel) (by decide +kernel) i
  have t0 := allturn 0
  change (ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 3 + 0))) = 2*π at t0
  simp only [add_zero] at t0
  have t1 := allturn 1
  change (ang p 1 2 0 + (ang p 1 3 0 + (ang p 1 2 4 + (ang p 1 3 5 + (ang p 1 4 5 + 0))))) = 2*π at t1
  simp only [ang_comm p,add_zero] at t1
  have t2 := allturn 2
  change (ang p 2 0 1 + (ang p 2 3 0 + (ang p 2 4 1 + (ang p 2 3 6 + (ang p 2 4 7 + (ang p 2 6 7 + 0)))))) = 2*π at t2
  simp only [ang_comm p,add_zero] at t2
  have t3 := allturn 3
  change (ang p 3 0 1 + (ang p 3 0 2 + (ang p 3 5 1 + (ang p 3 6 2 + (ang p 3 5 8 + (ang p 3 6 8 + 0)))))) = 2*π at t3
  simp only [ang_comm p,add_zero] at t3
  have t4 := allturn 4
  change (ang p 4 1 2 + (ang p 4 5 1 + (ang p 4 7 2 + (ang p 4 5 9 + (ang p 4 7 9 + 0))))) = 2*π at t4
  simp only [ang_comm p,add_zero] at t4
  have t5 := allturn 5
  change (ang p 5 1 3 + (ang p 5 1 4 + (ang p 5 8 3 + (ang p 5 9 4 + (ang p 5 8 10 + (ang p 5 9 10 + 0)))))) = 2*π at t5
  simp only [ang_comm p,add_zero] at t5
  have t6 := allturn 6
  change (ang p 6 2 3 + (ang p 6 7 2 + (ang p 6 8 3 + (ang p 6 7 10 + (ang p 6 8 10 + 0))))) = 2*π at t6
  simp only [ang_comm p,add_zero] at t6
  have t7 := allturn 7
  change (ang p 7 2 4 + (ang p 7 2 6 + (ang p 7 9 4 + (ang p 7 10 6 + (ang p 7 9 10 + 0))))) = 2*π at t7
  simp only [ang_comm p,add_zero] at t7
  have t8 := allturn 8
  change (ang p 8 3 5 + (ang p 8 3 6 + (ang p 8 10 5 + (ang p 8 10 6 + 0)))) = 2*π at t8
  simp only [ang_comm p,add_zero] at t8
  have t9 := allturn 9
  change (ang p 9 4 5 + (ang p 9 4 7 + (ang p 9 10 5 + (ang p 9 10 7 + 0)))) = 2*π at t9
  simp only [ang_comm p,add_zero] at t9
  have t10 := allturn 10
  change (ang p 10 5 8 + (ang p 10 5 9 + (ang p 10 6 7 + (ang p 10 6 8 + (ang p 10 7 9 + 0))))) = 2*π at t10
  simp only [add_zero] at t10
  have r1_2 : dot (p 1) (p 2) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=3) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have r1_3 : dot (p 1) (p 3) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=2) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have r2_3 : dot (p 2) (p 3) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=1) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have e1_2 := Bend.joint hp (f:=(0,1,2)) (g:=(1,2,4)) (a:=1) (b:=2) (c:=0) (d:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_2
  have e2_3 := Bend.joint hp (f:=(0,2,3)) (g:=(2,3,6)) (a:=2) (b:=3) (c:=0) (d:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e2_3
  have e4_5 := Bend.joint hp (f:=(1,4,5)) (g:=(4,5,9)) (a:=4) (b:=5) (c:=1) (d:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e4_5
  have e5_10 := Bend.joint hp (f:=(5,8,10)) (g:=(5,9,10)) (a:=5) (b:=10) (c:=8) (d:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e5_10
  have q_0 := Joined.Fine.face hp (i:=0) (j:=1) (k:=2) (by unfold tri; decide) pass0 rfl
    v8_rim v3_full v2_full (EdgePrice.rim r1_2) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr0,ang_comm p] at q_0
  have q_1 := Joined.Fine.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) pass1 rfl
    v8_rim v3_full v2_full (EdgePrice.rim r1_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr1,ang_comm p] at q_1
  have q_2 := Joined.Fine.face hp (i:=0) (j:=2) (k:=3) (by unfold tri; decide) pass2 rfl
    v9_rim v3_full v3_full (EdgePrice.rim r2_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_2
  have q_3 := Joined.Fine.face hp (i:=1) (j:=2) (k:=4) (by unfold tri; decide) pass3 rfl
    v8_full v7_full v8_rim (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_2)
  norm_num [pr3,ang_comm p] at q_3
  have q_4 := Joined.Fine.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) pass4 rfl
    v9_a807406771416396726272 v8_full v8_rim (EdgePrice.upper (a:=1540006201584619) (b:=9007199254740992) (by norm_num) h3_5) (EdgePrice.full _) (EdgePrice.rim r1_3)
  norm_num [pr4,ang_comm p] at q_4
  have q_5 := Joined.Fine.face hp (i:=1) (j:=4) (k:=5) (by unfold tri; decide) pass5 rfl
    v8_full v8_full v7_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr5,ang_comm p] at q_5
  have q_6 := Joined.Fine.face hp (i:=2) (j:=3) (k:=6) (by unfold tri; decide) pass6 rfl
    v8_full v8_full v9_rim (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_3)
  norm_num [pr6,ang_comm p] at q_6
  have q_7 := Joined.Polar.face hp (i:=2) (j:=4) (k:=7) (by unfold tri; decide) pass7 rfl
    v7_full v8_full v8_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr7,ang_comm p] at q_7
  have q_8 := Joined.Polar.face hp (i:=2) (j:=6) (k:=7) (by unfold tri; decide) pass8 rfl
    v7_full v8_full v8_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr8,ang_comm p] at q_8
  have q_9 := Joined.Polar.face hp (i:=3) (j:=5) (k:=8) (by unfold tri; decide) pass9 rfl
    v6_full v6_full v9_a807406771416396726272 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.upper (a:=1540006201584619) (b:=9007199254740992) (by norm_num) h3_5)
  norm_num [pr9,ang_comm p] at q_9
  have q_10 := Joined.Polar.face hp (i:=3) (j:=6) (k:=8) (by unfold tri; decide) pass10 rfl
    v5_full v6_full v8_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr10,ang_comm p] at q_10
  have q_11 := Joined.Polar.face hp (i:=4) (j:=5) (k:=9) (by unfold tri; decide) pass11 rfl
    v6_full v5_full v8_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr11,ang_comm p] at q_11
  have q_12 := Joined.Polar.face hp (i:=4) (j:=7) (k:=9) (by unfold tri; decide) pass12 rfl
    v5_full v5_full v7_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr12,ang_comm p] at q_12
  have q_13 := Joined.Polar.face hp (i:=5) (j:=8) (k:=10) (by unfold tri; decide) pass13 rfl
    v5_full v8_a807406771416396726272 v6_full (EdgePrice.full _) (EdgePrice.upper (a:=1540006201584619) (b:=9007199254740992) (by norm_num) h5_10) (EdgePrice.full _)
  norm_num [pr13,ang_comm p] at q_13
  have q_14 := Joined.Polar.face hp (i:=5) (j:=9) (k:=10) (by unfold tri; decide) pass14 rfl
    v5_full v8_a807406771416396726272 v6_full (EdgePrice.full _) (EdgePrice.upper (a:=1540006201584619) (b:=9007199254740992) (by norm_num) h5_10) (EdgePrice.full _)
  norm_num [pr14,ang_comm p] at q_14
  have q_15 := Joined.Polar.face hp (i:=6) (j:=7) (k:=10) (by unfold tri; decide) pass15 rfl
    v7_full v7_full v7_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr15,ang_comm p] at q_15
  have q_16 := Joined.Polar.face hp (i:=6) (j:=8) (k:=10) (by unfold tri; decide) pass16 rfl
    v5_full v7_full v5_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr16,ang_comm p] at q_16
  have q_17 := Joined.Polar.face hp (i:=7) (j:=9) (k:=10) (by unfold tri; decide) pass17 rfl
    v5_full v7_full v5_full (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr17,ang_comm p] at q_17
  have total_charge : (28703132:ℝ) ≤ (1048201)*(2*π) + net p := by
    unfold net
    linear_combination q_0 +
      q_1 +
      q_2 +
      q_3 +
      q_4 +
      q_5 +
      q_6 +
      q_7 +
      q_8 +
      q_9 +
      q_10 +
      q_11 +
      q_12 +
      q_13 +
      q_14 +
      q_15 +
      q_16 +
      q_17 +
      (-7890) * t0 +
      (86008) * t1 +
      (104381) * t2 +
      (81192) * t3 +
      (112379) * t4 +
      (139611) * t5 +
      (109790) * t6 +
      (117433) * t7 +
      (86340) * t8 +
      (111113) * t9 +
      (107844) * t10 +
      20481 * e1_2 +
      19502 * e2_3 +
      9242 * e4_5 +
      9303 * e5_10
  linarith only [total_charge,Real.pi_lt_d20]
theorem strong (p : Configuration 11) (hp : physical p mesh) (h3_5 : dot (p 3) (p 5) ≤ ((1540006201584619:ℤ):ℝ)/(9007199254740992:ℤ)) (h5_10 : dot (p 5) (p 10) ≤ ((1540006201584619:ℤ):ℝ)/(9007199254740992:ℤ)) :
    comparisonU < energy p := by
  apply physical_bound hp.1 credited
  rw [balance]
  norm_num
  linarith only [floor p hp h3_5 h5_10,total_out p hp]
#print axioms strong
end Thomson.Graph18.Joined.Deg.G486LLp
