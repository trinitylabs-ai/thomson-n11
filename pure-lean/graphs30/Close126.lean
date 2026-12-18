import SharedFaces
import Face126_7
import Faces126

/-! Ten reusable geometric bounds on the eighteen ordinary G126 faces.
There is no energy, stationarity or outside-root assumption. -/
namespace Thomson.Graph18.Pilot126
open Thomson.DelaunayHandoff ThreePhysicalGraphs CatalogDegreeTable
open Thomson.Frame3D Thomson.Sectors Thomson.G260 Thomson.Price13 Real
set_option maxHeartbeats 16000000
set_option maxRecDepth 15000
def mesh : List Face := [(0,1,2), (0,1,3), (0,2,3), (1,2,4), (1,3,5), (1,4,5), (2,3,6), (2,4,6), (3,5,7), (3,6,7), (4,5,8), (4,6,8), (5,7,9), (5,8,9), (6,7,10), (6,8,10), (7,8,9), (7,8,10)]
theorem registered : (chart 126).faces.map asFace = mesh := by decide +kernel
theorem impossible (p : Configuration 11) (hp : physical p mesh) : False := by
  have allturn (i : Idx) : turn p mesh i = 2*π :=
    Turn18.angle_sum_list hp (by decide +kernel) (by decide +kernel) i
  have t0 := allturn 0
  change (ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 3 + 0))) = 2*π at t0
  simp only [add_zero] at t0
  have t1 := allturn 1
  change (ang p 1 2 0 + (ang p 1 3 0 + (ang p 1 2 4 + (ang p 1 3 5 + (ang p 1 4 5 + 0))))) = 2*π at t1
  simp only [ang_comm p,add_zero] at t1
  have t2 := allturn 2
  change (ang p 2 0 1 + (ang p 2 3 0 + (ang p 2 4 1 + (ang p 2 3 6 + (ang p 2 4 6 + 0))))) = 2*π at t2
  simp only [ang_comm p,add_zero] at t2
  have t3 := allturn 3
  change (ang p 3 0 1 + (ang p 3 0 2 + (ang p 3 5 1 + (ang p 3 6 2 + (ang p 3 5 7 + (ang p 3 6 7 + 0)))))) = 2*π at t3
  simp only [ang_comm p,add_zero] at t3
  have t4 := allturn 4
  change (ang p 4 1 2 + (ang p 4 5 1 + (ang p 4 6 2 + (ang p 4 5 8 + (ang p 4 6 8 + 0))))) = 2*π at t4
  simp only [ang_comm p,add_zero] at t4
  have t5 := allturn 5
  change (ang p 5 1 3 + (ang p 5 1 4 + (ang p 5 7 3 + (ang p 5 8 4 + (ang p 5 7 9 + (ang p 5 8 9 + 0)))))) = 2*π at t5
  simp only [ang_comm p,add_zero] at t5
  have t6 := allturn 6
  change (ang p 6 2 3 + (ang p 6 2 4 + (ang p 6 7 3 + (ang p 6 8 4 + (ang p 6 7 10 + (ang p 6 8 10 + 0)))))) = 2*π at t6
  simp only [ang_comm p,add_zero] at t6
  have t7 := allturn 7
  change (ang p 7 3 5 + (ang p 7 3 6 + (ang p 7 9 5 + (ang p 7 10 6 + (ang p 7 8 9 + (ang p 7 8 10 + 0)))))) = 2*π at t7
  simp only [ang_comm p,add_zero] at t7
  have t8 := allturn 8
  change (ang p 8 4 5 + (ang p 8 4 6 + (ang p 8 9 5 + (ang p 8 10 6 + (ang p 8 9 7 + (ang p 8 10 7 + 0)))))) = 2*π at t8
  simp only [ang_comm p,add_zero] at t8
  have t9 := allturn 9
  change (ang p 9 5 7 + (ang p 9 5 8 + (ang p 9 7 8 + 0))) = 2*π at t9
  simp only [add_zero] at t9
  have t10 := allturn 10
  change (ang p 10 6 7 + (ang p 10 6 8 + (ang p 10 7 8 + 0))) = 2*π at t10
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
  have r5_7 : dot (p 5) (p 7) ≤ 22/100 := by
    apply trivalent_dot (c:=9) (d:=8) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t9]
  have r5_8 : dot (p 5) (p 8) ≤ 22/100 := by
    apply trivalent_dot (c:=9) (d:=7) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t9]
  have r6_7 : dot (p 6) (p 7) ≤ 22/100 := by
    apply trivalent_dot (c:=10) (d:=8) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t10]
  have r6_8 : dot (p 6) (p 8) ≤ 22/100 := by
    apply trivalent_dot (c:=10) (d:=7) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t10]
  have r7_8 : dot (p 7) (p 8) ≤ 22/100 := by
    apply trivalent_dot (c:=9) (d:=5) hp (by unfold tri; decide) (by unfold tri; decide) (by unfold tri; decide)
    try simp only [ang_comm p]
    linarith only [t9]
  have e1_3 := Bend.joint hp (f:=(0,1,3)) (g:=(1,3,5)) (a:=1) (b:=3) (c:=0) (d:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e1_3
  have e2_3 := Bend.joint hp (f:=(0,2,3)) (g:=(2,3,6)) (a:=2) (b:=3) (c:=0) (d:=6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum,ang_comm p] at e2_3
  have e7_8 := Bend.joint hp (f:=(7,8,9)) (g:=(7,8,10)) (a:=7) (b:=8) (c:=9) (d:=10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [edgeSum] at e7_8
  have q0 := SharedFaces.face hp (i:=0) (j:=1) (k:=2) (by unfold tri; decide) pass0 rfl
    (Or.inr ⟨rfl,r1_2⟩) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr0,ang_comm p] at q0
  have q1 := SharedFaces.face hp (i:=0) (j:=1) (k:=3) (by unfold tri; decide) pass1 rfl
    (Or.inr ⟨rfl,r1_3⟩) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr1,ang_comm p] at q1
  have q2 := SharedFaces.face hp (i:=0) (j:=2) (k:=3) (by unfold tri; decide) pass1 rfl
    (Or.inr ⟨rfl,r2_3⟩) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr1,ang_comm p] at q2
  have q3 := SharedFaces.face hp (i:=1) (j:=2) (k:=4) (by unfold tri; decide) pass2 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r1_2⟩)
  norm_num [pr2,ang_comm p] at q3
  have q4 := SharedFaces.face hp (i:=1) (j:=3) (k:=5) (by unfold tri; decide) pass3 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r1_3⟩)
  norm_num [pr3,ang_comm p] at q4
  have q6 := SharedFaces.face hp (i:=2) (j:=3) (k:=6) (by unfold tri; decide) pass3 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r2_3⟩)
  norm_num [pr3,ang_comm p] at q6
  have q5 := SharedFaces.face hp (i:=1) (j:=4) (k:=5) (by unfold tri; decide) pass4 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr4,ang_comm p] at q5
  have q7 := SharedFaces.face hp (i:=2) (j:=4) (k:=6) (by unfold tri; decide) pass4 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr4,ang_comm p] at q7
  have q8 := SharedFaces.face hp (i:=3) (j:=5) (k:=7) (by unfold tri; decide) pass5 rfl
    (Or.inr ⟨rfl,r5_7⟩) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr5,ang_comm p] at q8
  have q9 := SharedFaces.face hp (i:=3) (j:=6) (k:=7) (by unfold tri; decide) pass5 rfl
    (Or.inr ⟨rfl,r6_7⟩) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr5,ang_comm p] at q9
  have q10 := SharedFaces.face hp (i:=4) (j:=5) (k:=8) (by unfold tri; decide) pass6 rfl
    (Or.inr ⟨rfl,r5_8⟩) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr6,ang_comm p] at q10
  have q11 := SharedFaces.face hp (i:=4) (j:=6) (k:=8) (by unfold tri; decide) pass6 rfl
    (Or.inr ⟨rfl,r6_8⟩) (Or.inl rfl) (Or.inl rfl)
  norm_num [pr6,ang_comm p] at q11
  have q12 := SharedFaces.face hp (i:=5) (j:=7) (k:=9) (by unfold tri; decide) pass7 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r5_7⟩)
  norm_num [pr7,ang_comm p] at q12
  have q14 := SharedFaces.face hp (i:=6) (j:=7) (k:=10) (by unfold tri; decide) pass7 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r6_7⟩)
  norm_num [pr7,ang_comm p] at q14
  have q13 := SharedFaces.face hp (i:=5) (j:=8) (k:=9) (by unfold tri; decide) pass8 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r5_8⟩)
  norm_num [pr8,ang_comm p] at q13
  have q15 := SharedFaces.face hp (i:=6) (j:=8) (k:=10) (by unfold tri; decide) pass8 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r6_8⟩)
  norm_num [pr8,ang_comm p] at q15
  have q16 := SharedFaces.face hp (i:=7) (j:=8) (k:=9) (by unfold tri; decide) pass9 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r7_8⟩)
  norm_num [pr9,ang_comm p] at q16
  have q17 := SharedFaces.face hp (i:=7) (j:=8) (k:=10) (by unfold tri; decide) pass9 rfl
    (Or.inl rfl) (Or.inl rfl) (Or.inr ⟨rfl,r7_8⟩)
  norm_num [pr9,ang_comm p] at q17
  have bad : (135474:ℝ) ≤ 21561*(2*π) := by
    linear_combination q0 +
      q1 +
      q2 +
      q3 +
      q4 +
      q6 +
      q5 +
      q7 +
      q8 +
      q9 +
      q10 +
      q11 +
      q12 +
      q14 +
      q13 +
      q15 +
      q16 +
      q17 +
      (-5938) * t0 +
      (586) * t1 +
      (586) * t2 +
      (10000) * t3 +
      (8905) * t4 +
      (3140) * t5 +
      (3140) * t6 +
      (4554) * t7 +
      (3140) * t8 +
      (-3276) * t9 +
      (-3276) * t10 +
      2070 * e1_3 +
      2070 * e2_3 +
      3575 * e7_8
  linarith only [bad,Real.pi_lt_d4]

theorem no126 (p : Configuration 11) (hc : Registered.Cell 126 p) : False :=
  SharedFaces.by_geometry (g:=126) (by decide +kernel) registered impossible p hc

def geom13 := insert 126 geom12
def remaining31 := degreeSixIds.toFinset \ geom13
def nextTwelve := chosen.toFinset.erase 126

theorem counts13 : geom13.card = 13 ∧ remaining31.card = 31 ∧
    nextTwelve.card = 12 ∧ remaining31 = nextTwelve ∪ remaining19 := by decide +kernel

theorem thirteen_closed (g : ℕ) (hg : g ∈ geom13) (p : Configuration 11)
    (hc : Registered.Cell g p) : False := by
  rcases Finset.mem_insert.mp hg with rfl|h
  · exact no126 p hc
  · exact twelve_closed g h p hc

theorem assemble31 (rest : GraphObligations remaining31) : GraphObligations degreeSixIds.toFinset := by
  intro g hg p hp he hc
  by_cases h : g ∈ geom13
  · exact thirteen_closed g h p hc
  · exact rest g (Finset.mem_sdiff.mpr ⟨hg,h⟩) p hp he hc

/-- Only the remaining twelve local row sets are required on the energy route. -/
theorem assemble_rows (h : ∀ g ∈ nextTwelve, ∀ k ∈ SharedFaces.localRows g, Rows.support k)
    (rest : GraphObligations remaining19) : GraphObligations degreeSixIds.toFinset := by
  apply assemble31
  intro g hg p hp he hc
  rw [counts13.2.2.2] at hg
  rcases Finset.mem_union.mp hg with h12|h19
  · have won := SharedFaces.by_rows (List.mem_toFinset.mp (Finset.mem_erase.mp h12).2) (h g h12) p hc
    exact (not_lt_of_ge hp.2.2.2) ((lt_add_of_pos_right _ (by norm_num : (0:ℝ)<5775/10^7)).trans won)
  · exact rest g h19 p hp he hc

/-- Deduplicate all face obligations across the twelve energy-route graphs.
Two shared table entries are used only in the excluded graph. -/
def remainingRows : Finset ℕ := nextTwelve.biUnion SharedFaces.localRows

set_option maxHeartbeats 0 in
theorem row_counts : (SharedFaces.localRows 126).card = 9 ∧
    remainingRows.card = 44 ∧ Rows.used \ remainingRows = {58,73} ∧
    remainingRows ⊆ Rows.used := by decide +kernel

theorem assemble_shared (h : ∀ k ∈ remainingRows, Rows.support k)
    (rest : GraphObligations remaining19) : GraphObligations degreeSixIds.toFinset :=
  assemble_rows (fun g hg k hk => h k (Finset.mem_biUnion.mpr ⟨g,hg,hk⟩)) rest

end Thomson.Graph18.Pilot126

#print axioms Thomson.Graph18.Pilot126.row_counts
#print axioms Thomson.Graph18.Pilot126.assemble_shared
#check Thomson.Graph18.Pilot126.assemble_shared
#check Thomson.Graph18.Pilot126.no126
#print axioms Thomson.Graph18.Pilot126.no126
#print axioms Thomson.Graph18.Pilot126.thirteen_closed
#print axioms Thomson.Graph18.Pilot126.counts13
#print axioms Thomson.Graph18.Pilot126.assemble31
#print axioms Thomson.Graph18.Pilot126.assemble_rows
