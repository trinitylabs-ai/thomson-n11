import JoinedLedger
import JoinedFace
import Pay265

namespace Thomson.Graph18.Joined.G265
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
set_option maxHeartbeats 35000000
set_option maxRecDepth 18000
def mesh : List Face := [(0,1,2), (0,1,3), (0,2,3), (1,2,4), (1,3,5), (1,4,5), (2,3,6), (2,4,7), (2,6,7), (3,5,8), (3,6,8), (4,5,7), (5,7,9), (5,8,9), (6,7,10), (6,8,9), (6,9,10), (7,9,10)]
theorem chart_mesh : (chart 265).faces.map asFace = mesh := by decide +kernel
theorem code0 : code 0 = p0 := by decide +kernel
theorem code1 : code 1 = p1 := by decide +kernel
theorem code6 : code 6 = p6 := by decide +kernel
theorem code7 : code 7 = p7 := by decide +kernel
theorem code9 : code 9 = p9 := by decide +kernel
theorem code42 : code 42 = p42 := by decide +kernel
theorem code44 : code 44 = p44 := by decide +kernel
theorem code47 : code 47 = p47 := by decide +kernel
theorem code51 : code 51 = p51 := by decide +kernel
theorem code52 : code 52 = p52 := by decide +kernel
theorem worth_ok : worth (chart 265) 22184990 = true := by decide +kernel
theorem fits_ok : (chart 265).faces.all fits = true := by decide +kernel
noncomputable def net (p : Configuration 11) : ℝ :=
      (cutPay p44 (dot (p 1) (p 2)) + cutPay p1 (dot (p 0) (p 2)) + cutPay p0 (dot (p 0) (p 1))) +
      (cutPay p44 (dot (p 1) (p 3)) + cutPay p1 (dot (p 0) (p 3)) + cutPay p0 (dot (p 0) (p 1))) +
      (cutPay p52 (dot (p 2) (p 3)) + cutPay p1 (dot (p 0) (p 3)) + cutPay p1 (dot (p 0) (p 2))) +
      (cutPay p44 (dot (p 1) (p 2)) + cutPay p9 (dot (p 2) (p 4)) + cutPay p6 (dot (p 1) (p 4))) +
      (cutPay p47 (dot (p 3) (p 5)) + cutPay p44 (dot (p 1) (p 3)) + cutPay p42 (dot (p 1) (p 5))) +
      (cutPay p42 (dot (p 1) (p 5)) + cutPay p7 (dot (p 4) (p 5)) + cutPay p6 (dot (p 1) (p 4))) +
      (cutPay p51 (dot (p 3) (p 6)) + cutPay p51 (dot (p 2) (p 6)) + cutPay p52 (dot (p 2) (p 3))) +
      (cutPay p51 (dot (p 2) (p 7)) + cutPay p9 (dot (p 4) (p 7)) + cutPay p9 (dot (p 2) (p 4))) +
      (cutPay p51 (dot (p 2) (p 7)) + cutPay p51 (dot (p 2) (p 6)) + cutPay p52 (dot (p 6) (p 7))) +
      (cutPay p47 (dot (p 3) (p 5)) + cutPay p9 (dot (p 3) (p 8)) + cutPay p7 (dot (p 5) (p 8))) +
      (cutPay p51 (dot (p 3) (p 6)) + cutPay p9 (dot (p 6) (p 8)) + cutPay p9 (dot (p 3) (p 8))) +
      (cutPay p47 (dot (p 5) (p 7)) + cutPay p9 (dot (p 4) (p 7)) + cutPay p7 (dot (p 4) (p 5))) +
      (cutPay p47 (dot (p 5) (p 7)) + cutPay p44 (dot (p 7) (p 9)) + cutPay p42 (dot (p 5) (p 9))) +
      (cutPay p42 (dot (p 5) (p 9)) + cutPay p7 (dot (p 5) (p 8)) + cutPay p6 (dot (p 8) (p 9))) +
      (cutPay p52 (dot (p 6) (p 7)) + cutPay p1 (dot (p 7) (p 10)) + cutPay p1 (dot (p 6) (p 10))) +
      (cutPay p44 (dot (p 6) (p 9)) + cutPay p9 (dot (p 6) (p 8)) + cutPay p6 (dot (p 8) (p 9))) +
      (cutPay p44 (dot (p 6) (p 9)) + cutPay p1 (dot (p 6) (p 10)) + cutPay p0 (dot (p 9) (p 10))) +
      (cutPay p44 (dot (p 7) (p 9)) + cutPay p1 (dot (p 7) (p 10)) + cutPay p0 (dot (p 9) (p 10)))
theorem balance (p : Configuration 11) : ((chart 265).faces.map (packet p)).sum = net p := by
  have shape : (chart 265).faces = [⟨0,1,2,1⟩, ⟨0,1,3,1⟩, ⟨0,2,3,2⟩, ⟨4,1,2,18⟩, ⟨1,5,3,67⟩, ⟨4,1,5,13⟩, ⟨2,3,6,72⟩, ⟨4,2,7,17⟩, ⟨6,7,2,72⟩, ⟨8,5,3,15⟩, ⟨8,3,6,17⟩, ⟨4,5,7,15⟩, ⟨9,5,7,67⟩, ⟨8,9,5,13⟩, ⟨10,6,7,2⟩, ⟨8,9,6,18⟩, ⟨10,9,6,1⟩, ⟨10,9,7,1⟩] := by rfl
  rw [shape]
  simp only [List.map_cons,List.map_nil,List.sum_nil,List.sum_cons,add_zero]
  change (cutPay (code 44) (dot (p 1) (p 2)) + cutPay (code 1) (dot (p 2) (p 0)) + cutPay (code 0) (dot (p 0) (p 1))) + (
      (cutPay (code 44) (dot (p 1) (p 3)) + cutPay (code 1) (dot (p 3) (p 0)) + cutPay (code 0) (dot (p 0) (p 1))) + (
      (cutPay (code 52) (dot (p 2) (p 3)) + cutPay (code 1) (dot (p 3) (p 0)) + cutPay (code 1) (dot (p 0) (p 2))) + (
      (cutPay (code 44) (dot (p 1) (p 2)) + cutPay (code 9) (dot (p 2) (p 4)) + cutPay (code 6) (dot (p 4) (p 1))) + (
      (cutPay (code 47) (dot (p 5) (p 3)) + cutPay (code 44) (dot (p 3) (p 1)) + cutPay (code 42) (dot (p 1) (p 5))) + (
      (cutPay (code 42) (dot (p 1) (p 5)) + cutPay (code 7) (dot (p 5) (p 4)) + cutPay (code 6) (dot (p 4) (p 1))) + (
      (cutPay (code 51) (dot (p 3) (p 6)) + cutPay (code 51) (dot (p 6) (p 2)) + cutPay (code 52) (dot (p 2) (p 3))) + (
      (cutPay (code 51) (dot (p 2) (p 7)) + cutPay (code 9) (dot (p 7) (p 4)) + cutPay (code 9) (dot (p 4) (p 2))) + (
      (cutPay (code 51) (dot (p 7) (p 2)) + cutPay (code 51) (dot (p 2) (p 6)) + cutPay (code 52) (dot (p 6) (p 7))) + (
      (cutPay (code 47) (dot (p 5) (p 3)) + cutPay (code 9) (dot (p 3) (p 8)) + cutPay (code 7) (dot (p 8) (p 5))) + (
      (cutPay (code 51) (dot (p 3) (p 6)) + cutPay (code 9) (dot (p 6) (p 8)) + cutPay (code 9) (dot (p 8) (p 3))) + (
      (cutPay (code 47) (dot (p 5) (p 7)) + cutPay (code 9) (dot (p 7) (p 4)) + cutPay (code 7) (dot (p 4) (p 5))) + (
      (cutPay (code 47) (dot (p 5) (p 7)) + cutPay (code 44) (dot (p 7) (p 9)) + cutPay (code 42) (dot (p 9) (p 5))) + (
      (cutPay (code 42) (dot (p 9) (p 5)) + cutPay (code 7) (dot (p 5) (p 8)) + cutPay (code 6) (dot (p 8) (p 9))) + (
      (cutPay (code 52) (dot (p 6) (p 7)) + cutPay (code 1) (dot (p 7) (p 10)) + cutPay (code 1) (dot (p 10) (p 6))) + (
      (cutPay (code 44) (dot (p 9) (p 6)) + cutPay (code 9) (dot (p 6) (p 8)) + cutPay (code 6) (dot (p 8) (p 9))) + (
      (cutPay (code 44) (dot (p 9) (p 6)) + cutPay (code 1) (dot (p 6) (p 10)) + cutPay (code 0) (dot (p 10) (p 9))) + (
      (cutPay (code 44) (dot (p 9) (p 7)) + cutPay (code 1) (dot (p 7) (p 10)) + cutPay (code 0) (dot (p 10) (p 9)))))))))))))))))))) = net p
  simp only [net,code0,code1,code6,code7,code9,code42,code44,code47,code51,code52,dot_comm' (p 2) (p 0),dot_comm' (p 3) (p 0),dot_comm' (p 3) (p 1),dot_comm' (p 4) (p 1),dot_comm' (p 4) (p 2),dot_comm' (p 5) (p 3),dot_comm' (p 5) (p 4),dot_comm' (p 6) (p 2),dot_comm' (p 7) (p 2),dot_comm' (p 7) (p 4),dot_comm' (p 8) (p 3),dot_comm' (p 8) (p 5),dot_comm' (p 9) (p 5),dot_comm' (p 9) (p 6),dot_comm' (p 9) (p 7),dot_comm' (p 10) (p 6),dot_comm' (p 10) (p 9),add_assoc]
theorem floor (p : Configuration 11) (hp : physical p mesh) : (22184990:ℝ) ≤ net p := by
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
  change (ang p 4 1 2 + (ang p 4 5 1 + (ang p 4 7 2 + (ang p 4 5 7 + 0)))) = 2*π at t4
  simp only [ang_comm p,add_zero] at t4
  have t5 := allturn 5
  change (ang p 5 1 3 + (ang p 5 1 4 + (ang p 5 8 3 + (ang p 5 7 4 + (ang p 5 7 9 + (ang p 5 8 9 + 0)))))) = 2*π at t5
  simp only [ang_comm p,add_zero] at t5
  have t6 := allturn 6
  change (ang p 6 2 3 + (ang p 6 7 2 + (ang p 6 8 3 + (ang p 6 7 10 + (ang p 6 8 9 + (ang p 6 9 10 + 0)))))) = 2*π at t6
  simp only [ang_comm p,add_zero] at t6
  have t7 := allturn 7
  change (ang p 7 2 4 + (ang p 7 2 6 + (ang p 7 4 5 + (ang p 7 9 5 + (ang p 7 10 6 + (ang p 7 9 10 + 0)))))) = 2*π at t7
  simp only [ang_comm p,add_zero] at t7
  have t8 := allturn 8
  change (ang p 8 3 5 + (ang p 8 3 6 + (ang p 8 9 5 + (ang p 8 9 6 + 0)))) = 2*π at t8
  simp only [ang_comm p,add_zero] at t8
  have t9 := allturn 9
  change (ang p 9 5 7 + (ang p 9 5 8 + (ang p 9 6 8 + (ang p 9 10 6 + (ang p 9 10 7 + 0))))) = 2*π at t9
  simp only [ang_comm p,add_zero] at t9
  have t10 := allturn 10
  change (ang p 10 6 7 + (ang p 10 6 9 + (ang p 10 7 9 + 0))) = 2*π at t10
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
  have r6_7 : dot (p 6) (p 7) ≤ 22/100 := by
    apply trivalent_dot (c:=10) (d:=9) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t10]
  have r6_9 : dot (p 6) (p 9) ≤ 22/100 := by
    apply trivalent_dot (c:=10) (d:=7) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t10]
  have r7_9 : dot (p 7) (p 9) ≤ 22/100 := by
    apply trivalent_dot (c:=10) (d:=6) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t10]
  have e1_2 := Bend.joint hp (f:=(0,1,2)) (g:=(1,2,4)) (a:=1) (b:=2) (c:=0) (d:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_2
  have e2_3 := Bend.joint hp (f:=(0,2,3)) (g:=(2,3,6)) (a:=2) (b:=3) (c:=0) (d:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e2_3
  have e6_7 := Bend.joint hp (f:=(2,6,7)) (g:=(6,7,10)) (a:=6) (b:=7) (c:=2) (d:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e6_7
  have e6_9 := Bend.joint hp (f:=(6,8,9)) (g:=(6,9,10)) (a:=6) (b:=9) (c:=8) (d:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e6_9
  have q_0 := Joined.face hp (i:=0) (j:=1) (k:=2) (by unfold tri; decide) pass0 rfl
    v44 v1 v0 (EdgePrice.rim r1_2) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr0,ang_comm p] at q_0
  have q_16 := Joined.face hp (i:=10) (j:=9) (k:=6) (by unfold tri; decide) pass0 rfl
    v44 v1 v0 (EdgePrice.rim (by rw [dot_comm' (p 9) (p 6)]; exact r6_9)) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 9) (p 6), dot_comm' (p 10) (p 6), dot_comm' (p 10) (p 9)] at q_16
  norm_num [pr0,ang_comm p] at q_16
  have q_1 := Joined.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) pass1 rfl
    v44 v1 v0 (EdgePrice.rim r1_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr1,ang_comm p] at q_1
  have q_17 := Joined.face hp (i:=10) (j:=9) (k:=7) (by unfold tri; decide) pass1 rfl
    v44 v1 v0 (EdgePrice.rim (by rw [dot_comm' (p 9) (p 7)]; exact r7_9)) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 9) (p 7), dot_comm' (p 10) (p 7), dot_comm' (p 10) (p 9)] at q_17
  norm_num [pr1,ang_comm p] at q_17
  have q_2 := Joined.face hp (i:=0) (j:=2) (k:=3) (by unfold tri; decide) pass2 rfl
    v52 v1 v1 (EdgePrice.rim r2_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr2,ang_comm p] at q_2
  have q_14 := Joined.face hp (i:=10) (j:=6) (k:=7) (by unfold tri; decide) pass2 rfl
    v52 v1 v1 (EdgePrice.rim r6_7) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 10) (p 7), dot_comm' (p 10) (p 6)] at q_14
  norm_num [pr2,ang_comm p] at q_14
  have q_3 := Joined.face hp (i:=1) (j:=2) (k:=4) (by unfold tri; decide) pass3 rfl
    v9 v6 v44 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_2)
  norm_num [pr3,ang_comm p] at q_3
  have q_15 := Joined.face hp (i:=9) (j:=6) (k:=8) (by unfold tri; decide) pass3 rfl
    v9 v6 v44 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim (by rw [dot_comm' (p 9) (p 6)]; exact r6_9))
  rw [dot_comm' (p 9) (p 8), dot_comm' (p 9) (p 6)] at q_15
  norm_num [pr3,ang_comm p] at q_15
  have q_4 := Joined.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) pass4 rfl
    v47 v42 v44 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_3)
  norm_num [pr4,ang_comm p] at q_4
  have q_12 := Joined.face hp (i:=9) (j:=7) (k:=5) (by unfold tri; decide) pass4 rfl
    v47 v42 v44 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim (by rw [dot_comm' (p 9) (p 7)]; exact r7_9))
  rw [dot_comm' (p 7) (p 5), dot_comm' (p 9) (p 5), dot_comm' (p 9) (p 7)] at q_12
  norm_num [pr4,ang_comm p] at q_12
  have q_5 := Joined.face hp (i:=1) (j:=4) (k:=5) (by unfold tri; decide) pass5 rfl
    v7 v42 v6 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr5,ang_comm p] at q_5
  have q_13 := Joined.face hp (i:=9) (j:=8) (k:=5) (by unfold tri; decide) pass5 rfl
    v7 v42 v6 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 8) (p 5), dot_comm' (p 9) (p 5), dot_comm' (p 9) (p 8)] at q_13
  norm_num [pr5,ang_comm p] at q_13
  have q_6 := Joined.face hp (i:=2) (j:=3) (k:=6) (by unfold tri; decide) pass6 rfl
    v51 v51 v52 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_3)
  norm_num [pr6,ang_comm p] at q_6
  have q_8 := Joined.face hp (i:=6) (j:=7) (k:=2) (by unfold tri; decide) pass6 rfl
    v51 v51 v52 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r6_7)
  rw [dot_comm' (p 7) (p 2), dot_comm' (p 6) (p 2)] at q_8
  norm_num [pr6,ang_comm p] at q_8
  have q_7 := Joined.face hp (i:=2) (j:=4) (k:=7) (by unfold tri; decide) pass7 rfl
    v9 v51 v9 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr7,ang_comm p] at q_7
  have q_10 := Joined.face hp (i:=6) (j:=8) (k:=3) (by unfold tri; decide) pass7 rfl
    v9 v51 v9 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 8) (p 3), dot_comm' (p 6) (p 3)] at q_10
  norm_num [pr7,ang_comm p] at q_10
  have q_9 := Joined.face hp (i:=3) (j:=5) (k:=8) (by unfold tri; decide) pass8 rfl
    v7 v9 v47 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [pr8,ang_comm p] at q_9
  have q_11 := Joined.face hp (i:=7) (j:=5) (k:=4) (by unfold tri; decide) pass8 rfl
    v7 v9 v47 (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 5) (p 4), dot_comm' (p 7) (p 4), dot_comm' (p 7) (p 5)] at q_11
  norm_num [pr8,ang_comm p] at q_11
  have total_charge : (25934942:ℝ) ≤ (596822)*(2*π) + net p := by
    unfold net
    linear_combination q_0 +
      q_16 +
      q_1 +
      q_17 +
      q_2 +
      q_14 +
      q_3 +
      q_15 +
      q_4 +
      q_12 +
      q_5 +
      q_13 +
      q_6 +
      q_8 +
      q_7 +
      q_10 +
      q_9 +
      q_11 +
      (-100060) * t0 +
      (23058) * t1 +
      (130495) * t2 +
      (118950) * t3 +
      (38602) * t4 +
      (174732) * t5 +
      (130495) * t6 +
      (118950) * t7 +
      (38602) * t8 +
      (23058) * t9 +
      (-100060) * t10 +
      50853 * e1_2 +
      43087 * e2_3 +
      43087 * e6_7 +
      50853 * e6_9
  linarith only [total_charge,Real.pi_lt_d4]
theorem energy265 (x : Configuration 11) (hc : Registered.Cell 265 x) : comparisonU < energy x := by
  apply Joined.registered (g:=265) (by decide) worth_ok fits_ok _ x hc
  intro p hp
  rw [chart_mesh] at hp
  rw [balance]
  norm_num
  exact floor p hp
end Thomson.Graph18.Joined.G265
#print axioms Thomson.Graph18.Joined.G265.energy265
