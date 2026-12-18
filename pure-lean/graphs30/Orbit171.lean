import Charge171
import JoinedFace
namespace Thomson.Graph18.Joined.Deg.G171
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
open Thomson.Price13.Poly Thomson.Graph18.Fixed Thomson.Price13.Block
set_option maxHeartbeats 0
set_option maxRecDepth 28000
theorem floor (p : Configuration 11) (hp : physical p mesh) : (21947561:ℝ) ≤ net p := by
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
  change (ang p 3 0 1 + (ang p 3 4 0 + (ang p 3 5 1 + (ang p 3 4 7 + (ang p 3 5 7 + 0))))) = 2*π at t3
  simp only [ang_comm p,add_zero] at t3
  have t4 := allturn 4
  change (ang p 4 0 2 + (ang p 4 0 3 + (ang p 4 6 2 + (ang p 4 7 3 + (ang p 4 6 8 + (ang p 4 7 8 + 0)))))) = 2*π at t4
  simp only [ang_comm p,add_zero] at t4
  have t5 := allturn 5
  change (ang p 5 1 2 + (ang p 5 1 3 + (ang p 5 6 2 + (ang p 5 7 3 + (ang p 5 6 9 + (ang p 5 7 9 + 0)))))) = 2*π at t5
  simp only [ang_comm p,add_zero] at t5
  have t6 := allturn 6
  change (ang p 6 2 4 + (ang p 6 2 5 + (ang p 6 8 4 + (ang p 6 9 5 + (ang p 6 8 10 + (ang p 6 9 10 + 0)))))) = 2*π at t6
  simp only [ang_comm p,add_zero] at t6
  have t7 := allturn 7
  change (ang p 7 3 4 + (ang p 7 3 5 + (ang p 7 8 4 + (ang p 7 9 5 + (ang p 7 8 10 + (ang p 7 9 10 + 0)))))) = 2*π at t7
  simp only [ang_comm p,add_zero] at t7
  have t8 := allturn 8
  change (ang p 8 4 6 + (ang p 8 4 7 + (ang p 8 10 6 + (ang p 8 10 7 + 0)))) = 2*π at t8
  simp only [ang_comm p,add_zero] at t8
  have t9 := allturn 9
  change (ang p 9 5 6 + (ang p 9 5 7 + (ang p 9 10 6 + (ang p 9 10 7 + 0)))) = 2*π at t9
  simp only [ang_comm p,add_zero] at t9
  have t10 := allturn 10
  change (ang p 10 6 8 + (ang p 10 6 9 + (ang p 10 7 8 + (ang p 10 7 9 + 0)))) = 2*π at t10
  simp only [add_zero] at t10
  have q_0 := Joined.face hp (i:=0) (j:=1) (k:=2) (by unfold tri; decide) pass0 rfl
    v1_0 v1_0 v0_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr0,ang_comm p] at q_0
  have q_1 := Joined.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) pass0 rfl
    v1_0 v1_0 v0_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr0,ang_comm p] at q_1
  have q_2 := Joined.face hp (i:=0) (j:=2) (k:=4) (by unfold tri; decide) pass1 rfl
    v4_0 v2_0 v1_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr1,ang_comm p] at q_2
  have q_4 := Joined.face hp (i:=1) (j:=2) (k:=5) (by unfold tri; decide) pass1 rfl
    v4_0 v2_0 v1_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr1,ang_comm p] at q_4
  have q_3 := Joined.face hp (i:=0) (j:=3) (k:=4) (by unfold tri; decide) pass1 rfl
    v4_0 v2_0 v1_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr1,ang_comm p] at q_3
  have q_5 := Joined.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) pass1 rfl
    v4_0 v2_0 v1_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr1,ang_comm p] at q_5
  have q_6 := Joined.face hp (i:=2) (j:=4) (k:=6) (by unfold tri; decide) pass2 rfl
    v5_0 v4_0 v4_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_6
  have q_7 := Joined.face hp (i:=2) (j:=5) (k:=6) (by unfold tri; decide) pass2 rfl
    v5_0 v4_0 v4_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_7
  have q_8 := Joined.face hp (i:=3) (j:=4) (k:=7) (by unfold tri; decide) pass2 rfl
    v5_0 v4_0 v4_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_8
  have q_9 := Joined.face hp (i:=3) (j:=5) (k:=7) (by unfold tri; decide) pass2 rfl
    v5_0 v4_0 v4_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_9
  have q_10 := Joined.face hp (i:=4) (j:=6) (k:=8) (by unfold tri; decide) pass3 rfl
    v2_0 v2_0 v5_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_10
  have q_12 := Joined.face hp (i:=5) (j:=6) (k:=9) (by unfold tri; decide) pass3 rfl
    v2_0 v2_0 v5_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_12
  have q_11 := Joined.face hp (i:=4) (j:=7) (k:=8) (by unfold tri; decide) pass3 rfl
    v2_0 v2_0 v5_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_11
  have q_13 := Joined.face hp (i:=5) (j:=7) (k:=9) (by unfold tri; decide) pass3 rfl
    v2_0 v2_0 v5_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr3,ang_comm p] at q_13
  have q_14 := Joined.face hp (i:=6) (j:=8) (k:=10) (by unfold tri; decide) pass4 rfl
    v0_0 v2_0 v2_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr4,ang_comm p] at q_14
  have q_15 := Joined.face hp (i:=6) (j:=9) (k:=10) (by unfold tri; decide) pass4 rfl
    v0_0 v2_0 v2_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr4,ang_comm p] at q_15
  have q_16 := Joined.face hp (i:=7) (j:=8) (k:=10) (by unfold tri; decide) pass4 rfl
    v0_0 v2_0 v2_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr4,ang_comm p] at q_16
  have q_17 := Joined.face hp (i:=7) (j:=9) (k:=10) (by unfold tri; decide) pass4 rfl
    v0_0 v2_0 v2_0 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr4,ang_comm p] at q_17
  have total_charge : (27307018:ℝ) ≤ (852984)*(2*π) + net p := by
    unfold net
    linear_combination q_0 +
      q_1 +
      q_2 +
      q_4 +
      q_3 +
      q_5 +
      q_6 +
      q_7 +
      q_8 +
      q_9 +
      q_10 +
      q_12 +
      q_11 +
      q_13 +
      q_14 +
      q_15 +
      q_16 +
      q_17 +
      (26002) * t0 +
      (26002) * t1 +
      (103966) * t2 +
      (103966) * t3 +
      (165052) * t4 +
      (165052) * t5 +
      (134884) * t6 +
      (134884) * t7 +
      (27044) * t8 +
      (27044) * t9 +
      (-60912) * t10
  linarith only [total_charge,Real.pi_lt_d20]
theorem energy171 (p : Configuration 11) (hc : Registered.Cell 171 p) : comparisonU < energy p := by
  apply registered_price link credited _ p hc
  intro x hp
  rw [balance]
  norm_num
  linarith only [floor x hp,total_out x hp]
#print axioms energy171
end Thomson.Graph18.Joined.Deg.G171
