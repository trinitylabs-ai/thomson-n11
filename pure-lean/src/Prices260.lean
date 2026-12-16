import Handoff
import Combined
import RimCap
/-! Seven local support obligations for the G260 two-fan obstruction.
The three coordinates are the dots opposite vertices i,j,k, in order.
The virtual rims reverse the Gram determinant inequality. -/
namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Graph18 Thomson.Sectors Real

set_option maxHeartbeats 6500000
set_option maxRecDepth 12500

def rimHi : ℤ := 1038920626231321947014

structure Seven (a b c d r f g : ℝ) : Prop where
  A : ∀ x y z, Inside left18 right18 x → Inside left18 right18 y → Inside left18 rimHi z →
    0 ≤ shifted h18 x y z →
    a ≤ (-199:ℝ)*θ x y z + (-199:ℝ)*θ y x z + (648:ℝ)*θ z x y + (924:ℝ)*z + (-674:ℝ)*y + (-674:ℝ)*x
  B : ∀ x y z, Inside left18 right18 x → Inside left18 right18 y → Inside left18 rimHi z →
    0 ≤ shifted h18 x y z →
    b ≤ (-199:ℝ)*θ x y z + (769:ℝ)*θ y x z + (1000:ℝ)*θ z x y + (1709:ℝ)*z + (23:ℝ)*y + (-701:ℝ)*x
  C : ∀ x y z, Inside left18 right18 x → Inside left18 right18 y → Inside left18 right18 z →
    0 ≤ shifted h18 x y z →
    c ≤ (229:ℝ)*θ x y z + (220:ℝ)*θ y x z + (572:ℝ)*θ z x y + (674:ℝ)*z + (-23:ℝ)*y + (0:ℝ)*x
  D : ∀ x y z, Inside left18 right18 x → Inside left18 right18 y → Inside left18 right18 z →
    0 ≤ shifted h18 x y z →
    d ≤ (769:ℝ)*θ x y z + (1000:ℝ)*θ y x z + (769:ℝ)*θ z x y + (701:ℝ)*z + (0:ℝ)*y + (701:ℝ)*x
  R : ∀ x y z, Inside left18 rimHi x → Inside left18 rimHi y → Inside left18 rimHi z →
    shifted (cap^2) x y z ≤ 0 →
    r ≤ (-509:ℝ)*θ x y z + (-509:ℝ)*θ y x z + (-18:ℝ)*θ z x y + (-643:ℝ)*z + (-1002:ℝ)*y + (-1002:ℝ)*x
  F : ∀ x y z, Inside left18 rimHi x → Inside left18 right18 y → Inside left18 right18 z →
    0 ≤ shifted h18 x y z →
    f ≤ (170:ℝ)*θ x y z + (310:ℝ)*θ y x z + (310:ℝ)*θ z x y + (-24:ℝ)*z + (-24:ℝ)*y + (-281:ℝ)*x
  G : ∀ x y z, Inside left18 rimHi x → Inside left18 right18 y → Inside left18 right18 z →
    0 ≤ shifted h18 x y z →
    g ≤ (170:ℝ)*θ x y z + (310:ℝ)*θ y x z + (787:ℝ)*θ z x y + (24:ℝ)*z + (0:ℝ)*y + (-707:ℝ)*x

private theorem nearIn {x : ℝ} (hl : 2*h18-1 ≤ x) (hu : x ≤ 5667263/10000000) :
    Inside left18 right18 x := by
  unfold h18 at hl
  unfold Inside
  norm_num [left18,right18]
  constructor <;> linarith only [hu,hl]

private theorem tightIn {x : ℝ} (hh : Inside left18 right18 x) (hb : x ≤ 22/100) :
    Inside left18 rimHi x := by
  exact ⟨hh.1, by norm_num [rimHi];linarith only [hb]⟩

private theorem range {p : Configuration 11} (hp : physical p orig) {i j k : Idx}
    (e : tri orig i j k) :
    Inside left18 right18 (dot (p j) (p k)) ∧
    Inside left18 right18 (dot (p i) (p k)) ∧
    Inside left18 right18 (dot (p i) (p j)) ∧
    0 ≤ shifted h18 (dot (p j) (p k)) (dot (p i) (p k)) (dot (p i) (p j)) := by
  obtain ⟨ij,ik,jk,-⟩ := e.info hp
  obtain ⟨t,ht,hi,hj,hk,-⟩ := e
  obtain ⟨l,g⟩ := face_bounds hp ht hi hj hk
  refine ⟨nearIn (face_bounds hp ht hj hk hi).1 jk.2,nearIn (face_bounds hp ht hi hk hj).1 ik.2,
    nearIn l ij.2,?_⟩
  unfold shifted at g ⊢
  linear_combination g

private theorem θ_eq (p : Configuration 11) (i a b : Idx) :
    θ (dot (p a) (p b)) (dot (p i) (p b)) (dot (p i) (p a)) = ang p i a b := by
  unfold θ ang cosGap
  rw [mul_comm (dot (p i) (p b)) (dot (p i) (p a)),
      mul_comm (√(1-dot (p i) (p b)^2)) (√(1-dot (p i) (p a)^2))]

theorem six_rims {p : Configuration 11} (hp : physical p orig) :
    dot (p 1) (p 2) ≤ 22/100 ∧ dot (p 1) (p 3) ≤ 22/100 ∧ dot (p 2) (p 3) ≤ 22/100 ∧
    dot (p 8) (p 9) ≤ 22/100 ∧ dot (p 8) (p 7) ≤ 22/100 ∧ dot (p 9) (p 7) ≤ 22/100 := by
  have h0 := orig_turn hp 0
  have h10 := orig_turn hp 10
  change ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 3 + 0)) = 2*π at h0
  change ang p 10 7 8 + (ang p 10 7 9 + (ang p 10 8 9 + 0)) = 2*π at h10
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · apply trivalent_dot (c:=0) (d:=3) hp (by unfold tri;decide)
      (by unfold tri;decide) (by unfold tri;decide)
    simp only [ang_comm p,add_zero] at h0 ⊢
    linarith only [h0]
  · apply trivalent_dot (c:=0) (d:=2) hp (by unfold tri;decide)
      (by unfold tri;decide) (by unfold tri;decide)
    simp only [ang_comm p,add_zero] at h0 ⊢
    linarith only [h0]
  · apply trivalent_dot (c:=0) (d:=1) hp (by unfold tri;decide)
      (by unfold tri;decide) (by unfold tri;decide)
    simp only [ang_comm p,add_zero] at h0 ⊢
    linarith only [h0]
  · apply trivalent_dot (c:=10) (d:=7) hp (by unfold tri;decide)
      (by unfold tri;decide) (by unfold tri;decide)
    simp only [ang_comm p,add_zero] at h10 ⊢
    linarith only [h10]
  · apply trivalent_dot (c:=10) (d:=9) hp (by unfold tri;decide)
      (by unfold tri;decide) (by unfold tri;decide)
    simp only [ang_comm p,add_zero] at h10 ⊢
    linarith only [h10]
  · apply trivalent_dot (c:=10) (d:=8) hp (by unfold tri;decide)
      (by unfold tri;decide) (by unfold tri;decide)
    simp only [ang_comm p,add_zero] at h10 ⊢
    linarith only [h10]

theorem total {a b c d r f g : ℝ} (cost : Seven a b c d r f g)
    {p : Configuration 11} (z : Handoff p) :
    2*a+4*b+4*c+2*d+2*r+2*f+4*g ≤ 3730*(2*π) := by
  have hp := z.physical11
  have e45 := signedEdge hp (f:=(1,4,5)) (g:=(4,5,8))
    (a:=4) (b:=5) (c:=1) (d:=8)
    (by decide) (by decide) (by decide)
    (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide) (by decide)
  have e46 := signedEdge hp (f:=(2,4,6)) (g:=(4,6,9))
    (a:=4) (b:=6) (c:=2) (d:=9)
    (by decide) (by decide) (by decide)
    (Or.inr (Or.inl rfl)) (Or.inl rfl) (by decide) (by decide)
  unfold edgeSum at e45 e46
  simp only [ang_comm p] at e45 e46
  obtain ⟨w12,w13,w23,w89,w87,w97⟩ := six_rims hp
  obtain ⟨xA0,yA0,zA0,gA0⟩ := range hp (i:=1) (j:=2) (k:=4) (by unfold tri;decide)
  have hA0 := cost.A _ _ _ xA0 yA0 (tightIn zA0 w12) gA0
  have vA0 := θ_eq p 2 1 4
  have uA0 := θ_eq p 4 1 2
  rw [dot_comm' (p 2) (p 1)] at vA0
  rw [dot_comm' (p 4) (p 1),dot_comm' (p 4) (p 2)] at uA0
  rw [θ_eq p 1 2 4,vA0,uA0] at hA0
  try simp only [ang_comm p,dot_comm'] at hA0
  obtain ⟨xA1,yA1,zA1,gA1⟩ := range hp (i:=8) (j:=9) (k:=4) (by unfold tri;decide)
  have hA1 := cost.A _ _ _ xA1 yA1 (tightIn zA1 w89) gA1
  have vA1 := θ_eq p 9 8 4
  have uA1 := θ_eq p 4 8 9
  rw [dot_comm' (p 9) (p 8)] at vA1
  rw [dot_comm' (p 4) (p 8),dot_comm' (p 4) (p 9)] at uA1
  rw [θ_eq p 8 9 4,vA1,uA1] at hA1
  try simp only [ang_comm p,dot_comm'] at hA1
  obtain ⟨xB0,yB0,zB0,gB0⟩ := range hp (i:=1) (j:=3) (k:=5) (by unfold tri;decide)
  have hB0 := cost.B _ _ _ xB0 yB0 (tightIn zB0 w13) gB0
  have vB0 := θ_eq p 3 1 5
  have uB0 := θ_eq p 5 1 3
  rw [dot_comm' (p 3) (p 1)] at vB0
  rw [dot_comm' (p 5) (p 1),dot_comm' (p 5) (p 3)] at uB0
  rw [θ_eq p 1 3 5,vB0,uB0] at hB0
  try simp only [ang_comm p,dot_comm'] at hB0
  obtain ⟨xB1,yB1,zB1,gB1⟩ := range hp (i:=2) (j:=3) (k:=6) (by unfold tri;decide)
  have hB1 := cost.B _ _ _ xB1 yB1 (tightIn zB1 w23) gB1
  have vB1 := θ_eq p 3 2 6
  have uB1 := θ_eq p 6 2 3
  rw [dot_comm' (p 3) (p 2)] at vB1
  rw [dot_comm' (p 6) (p 2),dot_comm' (p 6) (p 3)] at uB1
  rw [θ_eq p 2 3 6,vB1,uB1] at hB1
  try simp only [ang_comm p,dot_comm'] at hB1
  obtain ⟨xB2,yB2,zB2,gB2⟩ := range hp (i:=8) (j:=7) (k:=5) (by unfold tri;decide)
  have hB2 := cost.B _ _ _ xB2 yB2 (tightIn zB2 w87) gB2
  have vB2 := θ_eq p 7 8 5
  have uB2 := θ_eq p 5 8 7
  rw [dot_comm' (p 7) (p 8)] at vB2
  rw [dot_comm' (p 5) (p 8),dot_comm' (p 5) (p 7)] at uB2
  rw [θ_eq p 8 7 5,vB2,uB2] at hB2
  try simp only [ang_comm p,dot_comm'] at hB2
  obtain ⟨xB3,yB3,zB3,gB3⟩ := range hp (i:=9) (j:=7) (k:=6) (by unfold tri;decide)
  have hB3 := cost.B _ _ _ xB3 yB3 (tightIn zB3 w97) gB3
  have vB3 := θ_eq p 7 9 6
  have uB3 := θ_eq p 6 9 7
  rw [dot_comm' (p 7) (p 9)] at vB3
  rw [dot_comm' (p 6) (p 9),dot_comm' (p 6) (p 7)] at uB3
  rw [θ_eq p 9 7 6,vB3,uB3] at hB3
  try simp only [ang_comm p,dot_comm'] at hB3
  obtain ⟨xC0,yC0,zC0,gC0⟩ := range hp (i:=1) (j:=4) (k:=5) (by unfold tri;decide)
  have hC0 := cost.C _ _ _ xC0 yC0 zC0 gC0
  have vC0 := θ_eq p 4 1 5
  have uC0 := θ_eq p 5 1 4
  rw [dot_comm' (p 4) (p 1)] at vC0
  rw [dot_comm' (p 5) (p 1),dot_comm' (p 5) (p 4)] at uC0
  rw [θ_eq p 1 4 5,vC0,uC0] at hC0
  try simp only [ang_comm p,dot_comm'] at hC0
  obtain ⟨xC1,yC1,zC1,gC1⟩ := range hp (i:=2) (j:=4) (k:=6) (by unfold tri;decide)
  have hC1 := cost.C _ _ _ xC1 yC1 zC1 gC1
  have vC1 := θ_eq p 4 2 6
  have uC1 := θ_eq p 6 2 4
  rw [dot_comm' (p 4) (p 2)] at vC1
  rw [dot_comm' (p 6) (p 2),dot_comm' (p 6) (p 4)] at uC1
  rw [θ_eq p 2 4 6,vC1,uC1] at hC1
  try simp only [ang_comm p,dot_comm'] at hC1
  obtain ⟨xC2,yC2,zC2,gC2⟩ := range hp (i:=8) (j:=4) (k:=5) (by unfold tri;decide)
  have hC2 := cost.C _ _ _ xC2 yC2 zC2 gC2
  have vC2 := θ_eq p 4 8 5
  have uC2 := θ_eq p 5 8 4
  rw [dot_comm' (p 4) (p 8)] at vC2
  rw [dot_comm' (p 5) (p 8),dot_comm' (p 5) (p 4)] at uC2
  rw [θ_eq p 8 4 5,vC2,uC2] at hC2
  try simp only [ang_comm p,dot_comm'] at hC2
  obtain ⟨xC3,yC3,zC3,gC3⟩ := range hp (i:=9) (j:=4) (k:=6) (by unfold tri;decide)
  have hC3 := cost.C _ _ _ xC3 yC3 zC3 gC3
  have vC3 := θ_eq p 4 9 6
  have uC3 := θ_eq p 6 9 4
  rw [dot_comm' (p 4) (p 9)] at vC3
  rw [dot_comm' (p 6) (p 9),dot_comm' (p 6) (p 4)] at uC3
  rw [θ_eq p 9 4 6,vC3,uC3] at hC3
  try simp only [ang_comm p,dot_comm'] at hC3
  obtain ⟨xD0,yD0,zD0,gD0⟩ := range hp (i:=3) (j:=5) (k:=7) (by unfold tri;decide)
  have hD0 := cost.D _ _ _ xD0 yD0 zD0 gD0
  have vD0 := θ_eq p 5 3 7
  have uD0 := θ_eq p 7 3 5
  rw [dot_comm' (p 5) (p 3)] at vD0
  rw [dot_comm' (p 7) (p 3),dot_comm' (p 7) (p 5)] at uD0
  rw [θ_eq p 3 5 7,vD0,uD0] at hD0
  try simp only [ang_comm p,dot_comm'] at hD0
  obtain ⟨xD1,yD1,zD1,gD1⟩ := range hp (i:=3) (j:=6) (k:=7) (by unfold tri;decide)
  have hD1 := cost.D _ _ _ xD1 yD1 zD1 gD1
  have vD1 := θ_eq p 6 3 7
  have uD1 := θ_eq p 7 3 6
  rw [dot_comm' (p 6) (p 3)] at vD1
  rw [dot_comm' (p 7) (p 3),dot_comm' (p 7) (p 6)] at uD1
  rw [θ_eq p 3 6 7,vD1,uD1] at hD1
  try simp only [ang_comm p,dot_comm'] at hD1
  have xR0 := (range hp (i:=0) (j:=2) (k:=3) (by unfold tri;decide)).1
  have yR0 := (range hp (i:=0) (j:=1) (k:=3) (by unfold tri;decide)).1
  have zR0 := (range hp (i:=0) (j:=1) (k:=2) (by unfold tri;decide)).1
  have gR0 : shifted (cap^2) (dot (p 2) (p 3)) (dot (p 1) (p 3)) (dot (p 1) (p 2)) ≤ 0 := by
    have h := z.leftRim
    unfold Rim shifted at h
    unfold shifted
    
    linear_combination h
  have hR0 := cost.R _ _ _ (tightIn xR0 w23) (tightIn yR0 w13) (tightIn zR0 w12) gR0
  have vR0 := θ_eq p 2 1 3
  have uR0 := θ_eq p 3 1 2
  rw [dot_comm' (p 2) (p 1)] at vR0
  rw [dot_comm' (p 3) (p 1),dot_comm' (p 3) (p 2)] at uR0
  rw [θ_eq p 1 2 3,vR0,uR0] at hR0
  try simp only [ang_comm p,dot_comm'] at hR0
  have xR1 := (range hp (i:=10) (j:=9) (k:=7) (by unfold tri;decide)).1
  have yR1 := (range hp (i:=10) (j:=8) (k:=7) (by unfold tri;decide)).1
  have zR1 := (range hp (i:=10) (j:=8) (k:=9) (by unfold tri;decide)).1
  have gR1 : shifted (cap^2) (dot (p 9) (p 7)) (dot (p 8) (p 7)) (dot (p 8) (p 9)) ≤ 0 := by
    have h := z.rightRim
    unfold Rim shifted at h
    unfold shifted
    rw [dot_comm' (p 9) (p 7),dot_comm' (p 8) (p 7)]
    linear_combination h
  have hR1 := cost.R _ _ _ (tightIn xR1 w97) (tightIn yR1 w87) (tightIn zR1 w89) gR1
  have vR1 := θ_eq p 9 8 7
  have uR1 := θ_eq p 7 8 9
  rw [dot_comm' (p 9) (p 8)] at vR1
  rw [dot_comm' (p 7) (p 8),dot_comm' (p 7) (p 9)] at uR1
  rw [θ_eq p 8 9 7,vR1,uR1] at hR1
  try simp only [ang_comm p,dot_comm'] at hR1
  obtain ⟨xF0,yF0,zF0,gF0⟩ := range hp (i:=0) (j:=1) (k:=2) (by unfold tri;decide)
  have hF0 := cost.F _ _ _ (tightIn xF0 w12) yF0 zF0 gF0
  have vF0 := θ_eq p 1 0 2
  have uF0 := θ_eq p 2 0 1
  rw [dot_comm' (p 1) (p 0)] at vF0
  rw [dot_comm' (p 2) (p 0),dot_comm' (p 2) (p 1)] at uF0
  rw [θ_eq p 0 1 2,vF0,uF0] at hF0
  try simp only [ang_comm p,dot_comm'] at hF0
  obtain ⟨xF1,yF1,zF1,gF1⟩ := range hp (i:=10) (j:=8) (k:=9) (by unfold tri;decide)
  have hF1 := cost.F _ _ _ (tightIn xF1 w89) yF1 zF1 gF1
  have vF1 := θ_eq p 8 10 9
  have uF1 := θ_eq p 9 10 8
  rw [dot_comm' (p 8) (p 10)] at vF1
  rw [dot_comm' (p 9) (p 10),dot_comm' (p 9) (p 8)] at uF1
  rw [θ_eq p 10 8 9,vF1,uF1] at hF1
  try simp only [ang_comm p,dot_comm'] at hF1
  obtain ⟨xG0,yG0,zG0,gG0⟩ := range hp (i:=0) (j:=1) (k:=3) (by unfold tri;decide)
  have hG0 := cost.G _ _ _ (tightIn xG0 w13) yG0 zG0 gG0
  have vG0 := θ_eq p 1 0 3
  have uG0 := θ_eq p 3 0 1
  rw [dot_comm' (p 1) (p 0)] at vG0
  rw [dot_comm' (p 3) (p 0),dot_comm' (p 3) (p 1)] at uG0
  rw [θ_eq p 0 1 3,vG0,uG0] at hG0
  try simp only [ang_comm p,dot_comm'] at hG0
  obtain ⟨xG1,yG1,zG1,gG1⟩ := range hp (i:=0) (j:=2) (k:=3) (by unfold tri;decide)
  have hG1 := cost.G _ _ _ (tightIn xG1 w23) yG1 zG1 gG1
  have vG1 := θ_eq p 2 0 3
  have uG1 := θ_eq p 3 0 2
  rw [dot_comm' (p 2) (p 0)] at vG1
  rw [dot_comm' (p 3) (p 0),dot_comm' (p 3) (p 2)] at uG1
  rw [θ_eq p 0 2 3,vG1,uG1] at hG1
  try simp only [ang_comm p,dot_comm'] at hG1
  obtain ⟨xG2,yG2,zG2,gG2⟩ := range hp (i:=10) (j:=8) (k:=7) (by unfold tri;decide)
  have hG2 := cost.G _ _ _ (tightIn xG2 w87) yG2 zG2 gG2
  have vG2 := θ_eq p 8 10 7
  have uG2 := θ_eq p 7 10 8
  rw [dot_comm' (p 8) (p 10)] at vG2
  rw [dot_comm' (p 7) (p 10),dot_comm' (p 7) (p 8)] at uG2
  rw [θ_eq p 10 8 7,vG2,uG2] at hG2
  try simp only [ang_comm p,dot_comm'] at hG2
  obtain ⟨xG3,yG3,zG3,gG3⟩ := range hp (i:=10) (j:=9) (k:=7) (by unfold tri;decide)
  have hG3 := cost.G _ _ _ (tightIn xG3 w97) yG3 zG3 gG3
  have vG3 := θ_eq p 9 10 7
  have uG3 := θ_eq p 7 10 9
  rw [dot_comm' (p 9) (p 10)] at vG3
  rw [dot_comm' (p 7) (p 10),dot_comm' (p 7) (p 9)] at uG3
  rw [θ_eq p 10 9 7,vG3,uG3] at hG3
  try simp only [ang_comm p,dot_comm'] at hG3
  have old0 := orig_turn hp 0
  change (ang p 0 1 2 + (ang p 0 1 3 + (ang p 0 2 3 + 0))) = 2*π at old0
  simp only [ang_comm p,add_zero] at old0
  have old1 := orig_turn hp 1
  change (ang p 1 2 0 + (ang p 1 3 0 + (ang p 1 2 4 + (ang p 1 3 5 + (ang p 1 4 5 + 0))))) = 2*π at old1
  simp only [ang_comm p,add_zero] at old1
  have old2 := orig_turn hp 2
  change (ang p 2 0 1 + (ang p 2 3 0 + (ang p 2 4 1 + (ang p 2 3 6 + (ang p 2 4 6 + 0))))) = 2*π at old2
  simp only [ang_comm p,add_zero] at old2
  have old3 := orig_turn hp 3
  change (ang p 3 0 1 + (ang p 3 0 2 + (ang p 3 5 1 + (ang p 3 6 2 + (ang p 3 5 7 + (ang p 3 6 7 + 0)))))) = 2*π at old3
  simp only [ang_comm p,add_zero] at old3
  have old7 := orig_turn hp 7
  change (ang p 7 3 5 + (ang p 7 3 6 + (ang p 7 8 5 + (ang p 7 9 6 + (ang p 7 8 10 + (ang p 7 9 10 + 0)))))) = 2*π at old7
  simp only [ang_comm p,add_zero] at old7
  have old8 := orig_turn hp 8
  change (ang p 8 4 5 + (ang p 8 9 4 + (ang p 8 5 7 + (ang p 8 10 7 + (ang p 8 9 10 + 0))))) = 2*π at old8
  simp only [ang_comm p,add_zero] at old8
  have old9 := orig_turn hp 9
  change (ang p 9 4 6 + (ang p 9 4 8 + (ang p 9 6 7 + (ang p 9 10 7 + (ang p 9 10 8 + 0))))) = 2*π at old9
  simp only [ang_comm p,add_zero] at old9
  have old10 := orig_turn hp 10
  change (ang p 10 7 8 + (ang p 10 7 9 + (ang p 10 8 9 + 0))) = 2*π at old10
  simp only [ang_comm p,add_zero] at old10
  have new1 := z.angles 1 (by decide) (by decide)
  change (ang p 1 2 4 + (ang p 1 3 5 + (ang p 1 4 5 + (ang p 1 2 3 + 0)))) = 2*π at new1
  simp only [ang_comm p,add_zero] at new1
  have new2 := z.angles 2 (by decide) (by decide)
  change (ang p 2 4 1 + (ang p 2 3 6 + (ang p 2 4 6 + (ang p 2 3 1 + 0)))) = 2*π at new2
  simp only [ang_comm p,add_zero] at new2
  have new3 := z.angles 3 (by decide) (by decide)
  change (ang p 3 5 1 + (ang p 3 6 2 + (ang p 3 5 7 + (ang p 3 6 7 + (ang p 3 1 2 + 0))))) = 2*π at new3
  simp only [ang_comm p,add_zero] at new3
  have new4 := z.angles 4 (by decide) (by decide)
  change (ang p 4 1 2 + (ang p 4 5 1 + (ang p 4 6 2 + (ang p 4 5 8 + (ang p 4 6 9 + (ang p 4 8 9 + 0)))))) = 2*π at new4
  simp only [ang_comm p,add_zero] at new4
  have new5 := z.angles 5 (by decide) (by decide)
  change (ang p 5 1 3 + (ang p 5 1 4 + (ang p 5 7 3 + (ang p 5 8 4 + (ang p 5 7 8 + 0))))) = 2*π at new5
  simp only [ang_comm p,add_zero] at new5
  have new6 := z.angles 6 (by decide) (by decide)
  change (ang p 6 2 3 + (ang p 6 2 4 + (ang p 6 7 3 + (ang p 6 9 4 + (ang p 6 7 9 + 0))))) = 2*π at new6
  simp only [ang_comm p,add_zero] at new6
  have new7 := z.angles 7 (by decide) (by decide)
  change (ang p 7 3 5 + (ang p 7 3 6 + (ang p 7 8 5 + (ang p 7 9 6 + (ang p 7 8 9 + 0))))) = 2*π at new7
  simp only [ang_comm p,add_zero] at new7
  have new8 := z.angles 8 (by decide) (by decide)
  change (ang p 8 4 5 + (ang p 8 9 4 + (ang p 8 5 7 + (ang p 8 9 7 + 0)))) = 2*π at new8
  simp only [ang_comm p,add_zero] at new8
  have new9 := z.angles 9 (by decide) (by decide)
  change (ang p 9 4 6 + (ang p 9 4 8 + (ang p 9 6 7 + (ang p 9 7 8 + 0)))) = 2*π at new9
  simp only [ang_comm p,add_zero] at new9
  linear_combination hA0 +
       hA1 +
       hB0 +
       hB1 +
       hB2 +
       hB3 +
       hC0 +
       hC1 +
       hC2 +
       hC3 +
       hD0 +
       hD1 +
       hR0 +
       hR1 +
       hF0 +
       hF1 +
       hG0 +
       hG1 +
       hG2 +
       hG3 +
       (170) * old0 +
       (310) * old1 +
       (310) * old2 +
       (787) * old3 +
       (787) * old7 +
       (310) * old8 +
       (310) * old9 +
       (170) * old10 +
       (-509) * new1 +
       (-509) * new2 +
       (-18) * new3 +
       (648) * new4 +
       (1000) * new5 +
       (1000) * new6 +
       (-18) * new7 +
       (-509) * new8 +
       (-509) * new9 +
       428 * e45 +
       428 * e46

theorem exclude260 {a b c d r f g : ℝ} (cost : Seven a b c d r f g)
    (hgt : 3730*(2*π) < 2*a+4*b+4*c+2*d+2*r+2*f+4*g)
    (p : Configuration 11) (h : Registered.Cell 260 p) : False := by
  obtain ⟨σ,z⟩ := handoff h
  exact hgt.not_ge (total cost z)

end Thomson.G260
#print axioms Thomson.G260.six_rims
#print axioms Thomson.G260.exclude260
