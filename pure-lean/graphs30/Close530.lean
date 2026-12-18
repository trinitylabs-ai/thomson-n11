import EdgePrice
import Fan530Hi
import Fan530Lo
import Close126

/- The two closed cases overlap at 437/1000. On the high side the same
   nine certificates are instantiated twice, with exchanged indices. -/
namespace Thomson.Graph18.Fan530
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
set_option maxHeartbeats 32000000
set_option maxRecDepth 18000
def mesh : List Face := [(0,1,2), (0,1,3), (0,2,3), (1,2,4), (1,3,5), (1,4,7), (1,5,7), (2,3,6), (2,4,7), (2,6,7), (3,5,8), (3,6,8), (5,7,9), (5,8,10), (5,9,10), (6,7,9), (6,8,10), (6,9,10)]
theorem registered : (chart 530).faces.map asFace = mesh := by decide +kernel
theorem impossible (p : Configuration 11) (hp : physical p mesh) : False := by
  have allturn (i : Idx) : turn p mesh i = 2*π :=
    Turn18.angle_sum_list hp (by decide +kernel) (by decide +kernel) i
  have t0 := allturn 0
  change (ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 3 + 0))) = 2*π at t0
  simp only [add_zero] at t0
  have t1 := allturn 1
  change (ang p 1 2 0 + (ang p 1 3 0 + (ang p 1 2 4 + (ang p 1 3 5 + (ang p 1 4 7 + (ang p 1 5 7 + 0)))))) = 2*π at t1
  simp only [ang_comm p,add_zero] at t1
  have t2 := allturn 2
  change (ang p 2 0 1 + (ang p 2 3 0 + (ang p 2 4 1 + (ang p 2 3 6 + (ang p 2 4 7 + (ang p 2 6 7 + 0)))))) = 2*π at t2
  simp only [ang_comm p,add_zero] at t2
  have t3 := allturn 3
  change (ang p 3 0 1 + (ang p 3 0 2 + (ang p 3 5 1 + (ang p 3 6 2 + (ang p 3 5 8 + (ang p 3 6 8 + 0)))))) = 2*π at t3
  simp only [ang_comm p,add_zero] at t3
  have t4 := allturn 4
  change (ang p 4 1 2 + (ang p 4 7 1 + (ang p 4 7 2 + 0))) = 2*π at t4
  simp only [ang_comm p,add_zero] at t4
  have t5 := allturn 5
  change (ang p 5 1 3 + (ang p 5 7 1 + (ang p 5 8 3 + (ang p 5 7 9 + (ang p 5 8 10 + (ang p 5 9 10 + 0)))))) = 2*π at t5
  simp only [ang_comm p,add_zero] at t5
  have t6 := allturn 6
  change (ang p 6 2 3 + (ang p 6 7 2 + (ang p 6 8 3 + (ang p 6 7 9 + (ang p 6 8 10 + (ang p 6 9 10 + 0)))))) = 2*π at t6
  simp only [ang_comm p,add_zero] at t6
  have t7 := allturn 7
  change (ang p 7 1 4 + (ang p 7 1 5 + (ang p 7 2 4 + (ang p 7 2 6 + (ang p 7 9 5 + (ang p 7 9 6 + 0)))))) = 2*π at t7
  simp only [ang_comm p,add_zero] at t7
  have t8 := allturn 8
  change (ang p 8 3 5 + (ang p 8 3 6 + (ang p 8 10 5 + (ang p 8 10 6 + 0)))) = 2*π at t8
  simp only [ang_comm p,add_zero] at t8
  have t9 := allturn 9
  change (ang p 9 5 7 + (ang p 9 10 5 + (ang p 9 6 7 + (ang p 9 10 6 + 0)))) = 2*π at t9
  simp only [ang_comm p,add_zero] at t9
  have t10 := allturn 10
  change (ang p 10 5 8 + (ang p 10 5 9 + (ang p 10 6 8 + (ang p 10 6 9 + 0)))) = 2*π at t10
  simp only [add_zero] at t10
  have r1_2 : dot (p 1) (p 2) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=3) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have r1_3 : dot (p 1) (p 3) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=2) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have r1_7 : dot (p 1) (p 7) ≤ 22/100 := by
    apply trivalent_dot (c:=4) (d:=2) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t4]
  have r2_3 : dot (p 2) (p 3) ≤ 22/100 := by
    apply trivalent_dot (c:=0) (d:=1) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t0]
  have r2_7 : dot (p 2) (p 7) ≤ 22/100 := by
    apply trivalent_dot (c:=4) (d:=1) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t4]
  have e1_2 := Bend.joint hp (f:=(0,1,2)) (g:=(1,2,4)) (a:=1) (b:=2) (c:=0) (d:=4)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_2
  have e1_3 := Bend.joint hp (f:=(0,1,3)) (g:=(1,3,5)) (a:=1) (b:=3) (c:=0) (d:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_3
  have e1_7 := Bend.joint hp (f:=(1,4,7)) (g:=(1,5,7)) (a:=1) (b:=7) (c:=4) (d:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_7
  have e2_3 := Bend.joint hp (f:=(0,2,3)) (g:=(2,3,6)) (a:=2) (b:=3) (c:=0) (d:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e2_3
  have e2_7 := Bend.joint hp (f:=(2,4,7)) (g:=(2,6,7)) (a:=2) (b:=7) (c:=4) (d:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e2_7
  have e5_10 := Bend.joint hp (f:=(5,8,10)) (g:=(5,9,10)) (a:=5) (b:=10) (c:=8) (d:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e5_10
  have e6_10 := Bend.joint hp (f:=(6,8,10)) (g:=(6,9,10)) (a:=6) (b:=10) (c:=8) (d:=9)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e6_10
  have small5 : dot (p 5) (p 10) ≤ ((437:ℤ):ℝ) / ((1000:ℤ):ℝ) := by
    apply le_of_not_gt
    intro large
    have qHi5_0 := EdgePrice.face hp (i:=0) (j:=1) (k:=2) (by unfold tri; decide) Hi.pass0 rfl
      (EdgePrice.rim r1_2) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr0,ang_comm p] at qHi5_0
    have qHi5_3 := EdgePrice.face hp (i:=4) (j:=1) (k:=2) (by unfold tri; decide) Hi.pass0 rfl
      (EdgePrice.rim r1_2) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 4) (p 2), dot_comm' (p 4) (p 1)] at qHi5_3
    norm_num [Hi.pr0,ang_comm p] at qHi5_3
    have qHi5_1 := EdgePrice.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) Hi.pass1 rfl
      (EdgePrice.rim r1_3) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr1,ang_comm p] at qHi5_1
    have qHi5_5 := EdgePrice.face hp (i:=4) (j:=1) (k:=7) (by unfold tri; decide) Hi.pass1 rfl
      (EdgePrice.rim r1_7) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 4) (p 1)] at qHi5_5
    norm_num [Hi.pr1,ang_comm p] at qHi5_5
    have qHi5_2 := EdgePrice.face hp (i:=0) (j:=2) (k:=3) (by unfold tri; decide) Hi.pass2 rfl
      (EdgePrice.rim r2_3) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr2,ang_comm p] at qHi5_2
    have qHi5_8 := EdgePrice.face hp (i:=4) (j:=2) (k:=7) (by unfold tri; decide) Hi.pass2 rfl
      (EdgePrice.rim r2_7) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 4) (p 2)] at qHi5_8
    norm_num [Hi.pr2,ang_comm p] at qHi5_8
    have qHi5_4 := EdgePrice.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) Hi.pass3 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_3)
    norm_num [Hi.pr3,ang_comm p] at qHi5_4
    have qHi5_6 := EdgePrice.face hp (i:=1) (j:=7) (k:=5) (by unfold tri; decide) Hi.pass3 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_7)
    rw [dot_comm' (p 7) (p 5)] at qHi5_6
    norm_num [Hi.pr3,ang_comm p] at qHi5_6
    have qHi5_7 := EdgePrice.face hp (i:=2) (j:=3) (k:=6) (by unfold tri; decide) Hi.pass4 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_3)
    norm_num [Hi.pr4,ang_comm p] at qHi5_7
    have qHi5_9 := EdgePrice.face hp (i:=2) (j:=7) (k:=6) (by unfold tri; decide) Hi.pass4 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_7)
    rw [dot_comm' (p 7) (p 6)] at qHi5_9
    norm_num [Hi.pr4,ang_comm p] at qHi5_9
    have qHi5_10 := EdgePrice.face hp (i:=3) (j:=5) (k:=8) (by unfold tri; decide) Hi.pass5 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr5,ang_comm p] at qHi5_10
    have qHi5_12 := EdgePrice.face hp (i:=7) (j:=5) (k:=9) (by unfold tri; decide) Hi.pass5 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 7) (p 5)] at qHi5_12
    norm_num [Hi.pr5,ang_comm p] at qHi5_12
    have qHi5_11 := EdgePrice.face hp (i:=3) (j:=6) (k:=8) (by unfold tri; decide) Hi.pass6 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr6,ang_comm p] at qHi5_11
    have qHi5_15 := EdgePrice.face hp (i:=7) (j:=6) (k:=9) (by unfold tri; decide) Hi.pass6 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 7) (p 6)] at qHi5_15
    norm_num [Hi.pr6,ang_comm p] at qHi5_15
    have qHi5_13 := EdgePrice.face hp (i:=5) (j:=8) (k:=10) (by unfold tri; decide) Hi.pass7 rfl
      (EdgePrice.full _) (EdgePrice.lower (a:=437) (b:=1000) (by decide) large.le) (EdgePrice.full _)
    norm_num [Hi.pr7,ang_comm p] at qHi5_13
    have qHi5_14 := EdgePrice.face hp (i:=5) (j:=9) (k:=10) (by unfold tri; decide) Hi.pass7 rfl
      (EdgePrice.full _) (EdgePrice.lower (a:=437) (b:=1000) (by decide) large.le) (EdgePrice.full _)
    norm_num [Hi.pr7,ang_comm p] at qHi5_14
    have qHi5_16 := EdgePrice.face hp (i:=6) (j:=8) (k:=10) (by unfold tri; decide) Hi.pass8 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr8,ang_comm p] at qHi5_16
    have qHi5_17 := EdgePrice.face hp (i:=6) (j:=9) (k:=10) (by unfold tri; decide) Hi.pass8 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr8,ang_comm p] at qHi5_17
    have bad : (-22639898:ℝ) ≤ (-3603437)*(2*π) := by
      linear_combination qHi5_0 +
        qHi5_3 +
        qHi5_1 +
        qHi5_5 +
        qHi5_2 +
        qHi5_8 +
        qHi5_4 +
        qHi5_6 +
        qHi5_7 +
        qHi5_9 +
        qHi5_10 +
        qHi5_12 +
        qHi5_11 +
        qHi5_15 +
        qHi5_13 +
        qHi5_14 +
        qHi5_16 +
        qHi5_17 +
        (-1000000) * t0 +
        (248712) * t1 +
        (413874) * t2 +
        (-348257) * t3 +
        (-1000000) * t4 +
        (756361) * t5 +
        (460857) * t6 +
        (-348257) * t7 +
        (-1000000) * t8 +
        (-1000000) * t9 +
        (-786727) * t10 +
        665090 * e1_2 +
        12253 * e2_3 +
        12253 * e2_7 +
        242322 * e6_10
    linarith only [bad,Real.pi_gt_d4]
  have small6 : dot (p 6) (p 10) ≤ ((437:ℤ):ℝ) / ((1000:ℤ):ℝ) := by
    apply le_of_not_gt
    intro large
    have qHi6_0 := EdgePrice.face hp (i:=0) (j:=2) (k:=1) (by unfold tri; decide) Hi.pass0 rfl
      (EdgePrice.rim (by rw [dot_comm' (p 2) (p 1)]; exact r1_2)) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 2) (p 1)] at qHi6_0
    norm_num [Hi.pr0,ang_comm p] at qHi6_0
    have qHi6_3 := EdgePrice.face hp (i:=4) (j:=2) (k:=1) (by unfold tri; decide) Hi.pass0 rfl
      (EdgePrice.rim (by rw [dot_comm' (p 2) (p 1)]; exact r1_2)) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 2) (p 1), dot_comm' (p 4) (p 1), dot_comm' (p 4) (p 2)] at qHi6_3
    norm_num [Hi.pr0,ang_comm p] at qHi6_3
    have qHi6_2 := EdgePrice.face hp (i:=0) (j:=2) (k:=3) (by unfold tri; decide) Hi.pass1 rfl
      (EdgePrice.rim r2_3) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr1,ang_comm p] at qHi6_2
    have qHi6_8 := EdgePrice.face hp (i:=4) (j:=2) (k:=7) (by unfold tri; decide) Hi.pass1 rfl
      (EdgePrice.rim r2_7) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 4) (p 2)] at qHi6_8
    norm_num [Hi.pr1,ang_comm p] at qHi6_8
    have qHi6_1 := EdgePrice.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) Hi.pass2 rfl
      (EdgePrice.rim r1_3) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr2,ang_comm p] at qHi6_1
    have qHi6_5 := EdgePrice.face hp (i:=4) (j:=1) (k:=7) (by unfold tri; decide) Hi.pass2 rfl
      (EdgePrice.rim r1_7) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 4) (p 1)] at qHi6_5
    norm_num [Hi.pr2,ang_comm p] at qHi6_5
    have qHi6_7 := EdgePrice.face hp (i:=2) (j:=3) (k:=6) (by unfold tri; decide) Hi.pass3 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_3)
    norm_num [Hi.pr3,ang_comm p] at qHi6_7
    have qHi6_9 := EdgePrice.face hp (i:=2) (j:=7) (k:=6) (by unfold tri; decide) Hi.pass3 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_7)
    rw [dot_comm' (p 7) (p 6)] at qHi6_9
    norm_num [Hi.pr3,ang_comm p] at qHi6_9
    have qHi6_4 := EdgePrice.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) Hi.pass4 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_3)
    norm_num [Hi.pr4,ang_comm p] at qHi6_4
    have qHi6_6 := EdgePrice.face hp (i:=1) (j:=7) (k:=5) (by unfold tri; decide) Hi.pass4 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_7)
    rw [dot_comm' (p 7) (p 5)] at qHi6_6
    norm_num [Hi.pr4,ang_comm p] at qHi6_6
    have qHi6_11 := EdgePrice.face hp (i:=3) (j:=6) (k:=8) (by unfold tri; decide) Hi.pass5 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr5,ang_comm p] at qHi6_11
    have qHi6_15 := EdgePrice.face hp (i:=7) (j:=6) (k:=9) (by unfold tri; decide) Hi.pass5 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 7) (p 6)] at qHi6_15
    norm_num [Hi.pr5,ang_comm p] at qHi6_15
    have qHi6_10 := EdgePrice.face hp (i:=3) (j:=5) (k:=8) (by unfold tri; decide) Hi.pass6 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr6,ang_comm p] at qHi6_10
    have qHi6_12 := EdgePrice.face hp (i:=7) (j:=5) (k:=9) (by unfold tri; decide) Hi.pass6 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    rw [dot_comm' (p 7) (p 5)] at qHi6_12
    norm_num [Hi.pr6,ang_comm p] at qHi6_12
    have qHi6_16 := EdgePrice.face hp (i:=6) (j:=8) (k:=10) (by unfold tri; decide) Hi.pass7 rfl
      (EdgePrice.full _) (EdgePrice.lower (a:=437) (b:=1000) (by decide) large.le) (EdgePrice.full _)
    norm_num [Hi.pr7,ang_comm p] at qHi6_16
    have qHi6_17 := EdgePrice.face hp (i:=6) (j:=9) (k:=10) (by unfold tri; decide) Hi.pass7 rfl
      (EdgePrice.full _) (EdgePrice.lower (a:=437) (b:=1000) (by decide) large.le) (EdgePrice.full _)
    norm_num [Hi.pr7,ang_comm p] at qHi6_17
    have qHi6_13 := EdgePrice.face hp (i:=5) (j:=8) (k:=10) (by unfold tri; decide) Hi.pass8 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr8,ang_comm p] at qHi6_13
    have qHi6_14 := EdgePrice.face hp (i:=5) (j:=9) (k:=10) (by unfold tri; decide) Hi.pass8 rfl
      (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
    norm_num [Hi.pr8,ang_comm p] at qHi6_14
    have bad : (-22639898:ℝ) ≤ (-3603437)*(2*π) := by
      linear_combination qHi6_0 +
        qHi6_3 +
        qHi6_2 +
        qHi6_8 +
        qHi6_1 +
        qHi6_5 +
        qHi6_7 +
        qHi6_9 +
        qHi6_4 +
        qHi6_6 +
        qHi6_11 +
        qHi6_15 +
        qHi6_10 +
        qHi6_12 +
        qHi6_16 +
        qHi6_17 +
        qHi6_13 +
        qHi6_14 +
        (-1000000) * t0 +
        (248712) * t2 +
        (413874) * t1 +
        (-348257) * t3 +
        (-1000000) * t4 +
        (756361) * t6 +
        (460857) * t5 +
        (-348257) * t7 +
        (-1000000) * t8 +
        (-1000000) * t9 +
        (-786727) * t10 +
        665090 * e1_2 +
        12253 * e1_3 +
        12253 * e1_7 +
        242322 * e5_10
    linarith only [bad,Real.pi_gt_d4]
  have qLo5_0 := EdgePrice.face hp (i:=0) (j:=1) (k:=2) (by unfold tri; decide) Lo.pass0 rfl
    (EdgePrice.rim r1_2) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [Lo.pr0,ang_comm p] at qLo5_0
  have qLo5_3 := EdgePrice.face hp (i:=4) (j:=1) (k:=2) (by unfold tri; decide) Lo.pass0 rfl
    (EdgePrice.rim r1_2) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 4) (p 2), dot_comm' (p 4) (p 1)] at qLo5_3
  norm_num [Lo.pr0,ang_comm p] at qLo5_3
  have qLo5_1 := EdgePrice.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) Lo.pass1 rfl
    (EdgePrice.rim r1_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [Lo.pr1,ang_comm p] at qLo5_1
  have qLo5_5 := EdgePrice.face hp (i:=4) (j:=1) (k:=7) (by unfold tri; decide) Lo.pass1 rfl
    (EdgePrice.rim r1_7) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 4) (p 1)] at qLo5_5
  norm_num [Lo.pr1,ang_comm p] at qLo5_5
  have qLo5_2 := EdgePrice.face hp (i:=0) (j:=2) (k:=3) (by unfold tri; decide) Lo.pass1 rfl
    (EdgePrice.rim r2_3) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [Lo.pr1,ang_comm p] at qLo5_2
  have qLo5_8 := EdgePrice.face hp (i:=4) (j:=2) (k:=7) (by unfold tri; decide) Lo.pass1 rfl
    (EdgePrice.rim r2_7) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 4) (p 2)] at qLo5_8
  norm_num [Lo.pr1,ang_comm p] at qLo5_8
  have qLo5_4 := EdgePrice.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) Lo.pass2 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_3)
  norm_num [Lo.pr2,ang_comm p] at qLo5_4
  have qLo5_6 := EdgePrice.face hp (i:=1) (j:=7) (k:=5) (by unfold tri; decide) Lo.pass2 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r1_7)
  rw [dot_comm' (p 7) (p 5)] at qLo5_6
  norm_num [Lo.pr2,ang_comm p] at qLo5_6
  have qLo5_7 := EdgePrice.face hp (i:=2) (j:=3) (k:=6) (by unfold tri; decide) Lo.pass2 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_3)
  norm_num [Lo.pr2,ang_comm p] at qLo5_7
  have qLo5_9 := EdgePrice.face hp (i:=2) (j:=7) (k:=6) (by unfold tri; decide) Lo.pass2 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.rim r2_7)
  rw [dot_comm' (p 7) (p 6)] at qLo5_9
  norm_num [Lo.pr2,ang_comm p] at qLo5_9
  have qLo5_10 := EdgePrice.face hp (i:=3) (j:=5) (k:=8) (by unfold tri; decide) Lo.pass3 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [Lo.pr3,ang_comm p] at qLo5_10
  have qLo5_12 := EdgePrice.face hp (i:=7) (j:=5) (k:=9) (by unfold tri; decide) Lo.pass3 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 7) (p 5)] at qLo5_12
  norm_num [Lo.pr3,ang_comm p] at qLo5_12
  have qLo5_11 := EdgePrice.face hp (i:=3) (j:=6) (k:=8) (by unfold tri; decide) Lo.pass3 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  norm_num [Lo.pr3,ang_comm p] at qLo5_11
  have qLo5_15 := EdgePrice.face hp (i:=7) (j:=6) (k:=9) (by unfold tri; decide) Lo.pass3 rfl
    (EdgePrice.full _) (EdgePrice.full _) (EdgePrice.full _)
  rw [dot_comm' (p 7) (p 6)] at qLo5_15
  norm_num [Lo.pr3,ang_comm p] at qLo5_15
  have qLo5_13 := EdgePrice.face hp (i:=5) (j:=8) (k:=10) (by unfold tri; decide) Lo.pass4 rfl
    (EdgePrice.full _) (EdgePrice.upper (a:=437) (b:=1000) (by decide) small5) (EdgePrice.full _)
  norm_num [Lo.pr4,ang_comm p] at qLo5_13
  have qLo5_14 := EdgePrice.face hp (i:=5) (j:=9) (k:=10) (by unfold tri; decide) Lo.pass4 rfl
    (EdgePrice.full _) (EdgePrice.upper (a:=437) (b:=1000) (by decide) small5) (EdgePrice.full _)
  norm_num [Lo.pr4,ang_comm p] at qLo5_14
  have qLo5_16 := EdgePrice.face hp (i:=6) (j:=8) (k:=10) (by unfold tri; decide) Lo.pass4 rfl
    (EdgePrice.full _) (EdgePrice.upper (a:=437) (b:=1000) (by decide) small6) (EdgePrice.full _)
  norm_num [Lo.pr4,ang_comm p] at qLo5_16
  have qLo5_17 := EdgePrice.face hp (i:=6) (j:=9) (k:=10) (by unfold tri; decide) Lo.pass4 rfl
    (EdgePrice.full _) (EdgePrice.upper (a:=437) (b:=1000) (by decide) small6) (EdgePrice.full _)
  norm_num [Lo.pr4,ang_comm p] at qLo5_17
  have bad : (10849900:ℝ) ≤ (1726400)*(2*π) := by
    linear_combination qLo5_0 +
      qLo5_3 +
      qLo5_1 +
      qLo5_5 +
      qLo5_2 +
      qLo5_8 +
      qLo5_4 +
      qLo5_6 +
      qLo5_7 +
      qLo5_9 +
      qLo5_10 +
      qLo5_12 +
      qLo5_11 +
      qLo5_15 +
      qLo5_13 +
      qLo5_14 +
      qLo5_16 +
      qLo5_17 +
      (-336723) * t0 +
      (370705) * t1 +
      (370705) * t2 +
      (370705) * t3 +
      (-336723) * t4 +
      (1000000) * t5 +
      (1000000) * t6 +
      (370705) * t7 +
      (-166500) * t8 +
      (-166500) * t9 +
      (-749974) * t10 +
      354501 * e1_2
  linarith only [bad,Real.pi_lt_d4]

theorem no530 (p : Configuration 11) (hc : Registered.Cell 530 p) : False :=
  SharedFaces.by_geometry (g:=530) (by decide +kernel) registered impossible p hc

open Pilot126
def geom14 := insert 530 geom13
def remaining30 := degreeSixIds.toFinset \ geom14
def nextEleven := nextTwelve.erase 530
def rows40 := nextEleven.biUnion SharedFaces.localRows

set_option maxHeartbeats 0 in
theorem counts14 : geom14.card = 14 ∧ remaining30.card = 30 ∧
    nextEleven.card = 11 ∧ remaining30 = nextEleven ∪ remaining19 ∧
    rows40.card = 40 ∧ remainingRows \ rows40 = {3,4,21,71} ∧
    rows40 ⊆ remainingRows := by decide +kernel

theorem fourteen_closed (g : ℕ) (hg : g ∈ geom14) (p : Configuration 11)
    (hc : Registered.Cell g p) : False := by
  rcases Finset.mem_insert.mp hg with rfl|h
  · exact no530 p hc
  · exact thirteen_closed g h p hc

theorem assemble30 (rest : GraphObligations remaining30) :
    GraphObligations degreeSixIds.toFinset := by
  intro g hg p hp he hc
  by_cases h : g ∈ geom14
  · exact fourteen_closed g h p hc
  · exact rest g (Finset.mem_sdiff.mpr ⟨hg,h⟩) p hp he hc

theorem assemble40 (h : ∀ k ∈ rows40, Rows.support k)
    (rest : GraphObligations remaining19) : GraphObligations degreeSixIds.toFinset := by
  apply assemble30
  intro g hg p hp he hc
  rw [counts14.2.2.2.1] at hg
  rcases Finset.mem_union.mp hg with hg|hg
  · have won := SharedFaces.by_rows
      (List.mem_toFinset.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2)
      (fun k hk => h k (Finset.mem_biUnion.mpr ⟨g,hg,hk⟩)) p hc
    exact (not_lt_of_ge hp.2.2.2) ((lt_add_of_pos_right _ (by norm_num : (0:ℝ)<5775/10^7)).trans won)
  · exact rest g hg p hp he hc

end Thomson.Graph18.Fan530
#check Thomson.Graph18.Fan530.no530
#print axioms Thomson.Graph18.Fan530.no530
#print axioms Thomson.Graph18.Fan530.fourteen_closed
#print axioms Thomson.Graph18.Fan530.counts14
#print axioms Thomson.Graph18.Fan530.assemble30
#print axioms Thomson.Graph18.Fan530.assemble40

