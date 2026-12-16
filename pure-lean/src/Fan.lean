import GraphSeven
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Removal of a degree-three fan via the equality case of the angle triangle inequality. -/
namespace Thomson.G260
open Thomson.DelaunayHandoff ThreePhysicalGraphs
open Thomson.Sectors Thomson.Graph18 Real
open InnerProductGeometry RealInnerProductSpace
open scoped NNReal

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000

abbrev Idx := Fin 11
abbrev V := EuclideanSpace ℝ (Fin 3)
def pt (p : Configuration 11) (i : Idx) : V := WithLp.toLp 2 (p i)
def tanV (p : Configuration 11) (i a : Idx) : V :=
  pt p a - dot (p i) (p a) • pt p i
def ang (p : Configuration 11) (i a b : Idx) : ℝ := arccos (cosGap p i a b)

theorem ang_comm (p : Configuration 11) (i a b : Idx) : ang p i a b = ang p i b a := by
  unfold ang; rw [cosGap_symm]

theorem pt_dot (p : Configuration 11) (i j : Idx) :
    ⟪pt p i, pt p j⟫ = dot (p i) (p j) := by
  change dotProduct (p j) (star (p i)) = _
  simp [dotProduct,dot,mul_comm]

variable {p : Configuration 11} {fs : List Face} {i j a b c d : Idx}

theorem tv_inner (hs : OnUnitSphere p) (i a b : Idx) :
    ⟪tanV p i a, tanV p i b⟫ =
      dot (p a) (p b) - dot (p i) (p a) * dot (p i) (p b) := by
  simp only [tanV,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    pt_dot,unit_dot hs,dot_comm' (p a) (p i)]
  ring

theorem tv_norm (hs : OnUnitSphere p) (i a : Idx) :
    ‖tanV p i a‖ = √(1-dot (p i) (p a)^2) := by
  rw [← Real.sqrt_sq (norm_nonneg (tanV p i a)),← real_inner_self_eq_norm_sq,
    tv_inner hs,unit_dot hs,pow_two]

theorem tv_angle (hs : OnUnitSphere p) (i a b : Idx) :
    angle (tanV p i a) (tanV p i b) = ang p i a b := by
  rw [angle,tv_inner hs,tv_norm hs,tv_norm hs]; rfl

def Near (p : Configuration 11) (i j : Idx) : Prop :=
  -1/4 < dot (p i) (p j) ∧ dot (p i) (p j) ≤ (5667263/10000000 : ℝ)

theorem Near.rev (h : Near p i j) : Near p j i := by
  unfold Near;rw [dot_comm'];exact h

theorem Near.ne0 (h : Near p i j) (hs : OnUnitSphere p) : tanV p i j ≠ 0 := by
  rw [← norm_ne_zero_iff,tv_norm hs]
  exact (Real.sqrt_pos.mpr (by nlinarith only [h.1,h.2])).ne'

def tri (fs : List Face) (i j k : Idx) : Prop :=
  ∃ f ∈ fs, (i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) ∧ (j=f.1 ∨ j=f.2.1 ∨ j=f.2.2) ∧
    (k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem tri.info (h : tri fs c a b) (hp : physical p fs) :
    Near p c a ∧ Near p c b ∧ Near p a b ∧ ang p c a b < π := by
  obtain ⟨f,hf,hc,ha,hb,hca,hcb,hab⟩ := h
  have near {i j k : Idx} (hi : i=f.1 ∨ i=f.2.1 ∨ i=f.2.2)
      (hj : j=f.1 ∨ j=f.2.1 ∨ j=f.2.2) (hk : k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) (hij : i ≠ j) :
      Near p i j := by
    refine ⟨lt_of_lt_of_le (by norm_num [h18]) (face_bounds hp hf hi hj hk).1,?_⟩
    rcases lt_or_gt_of_ne hij with h|h
    · exact hp.2.2.2.2.2.1 _ _ h
    · rw [dot_comm'];exact hp.2.2.2.2.2.1 _ _ h
  have u := near hc ha hb hca
  have v := near hc hb ha hcb
  refine ⟨u,v,near ha hb hc hab,?_⟩
  have hbnd := (bounds18 hp hf hc ha hb hca hcb hab).2.1
  unfold ang
  linarith only [hbnd,u.2,v.2,Real.pi_gt_d2]

def PosComb (p : Configuration 11) (c a b d : Idx) : Prop :=
  ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    pt p c = x • pt p a + y • pt p b + z • pt p d

theorem PosComb.rotate (h : PosComb p c a b d) : PosComb p c b d a := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  exact ⟨y,z,x,hy,hz,hx,by rw [eq];abel⟩

theorem PosComb.corner (h : PosComb p c a b d) (hs : OnUnitSphere p) (ha : Near p a c) :
    ang p a b d = ang p a b c + ang p a c d := by
  obtain ⟨x,y,z,hx,hy,hz,eq⟩ := h
  rw [← tv_angle hs, ← tv_angle hs, ← tv_angle hs]
  apply angle_eq_angle_add_add_angle_add_of_mem_span (ha.ne0 hs)
  rw [Submodule.mem_span_pair]
  refine ⟨⟨y,hy⟩,⟨z,hz⟩,?_⟩
  have inner := congrArg (fun q => ⟪pt p a,q⟫) eq
  simp only [inner_add_right,real_inner_smul_right,pt_dot,unit_dot hs] at inner
  change y • tanV p a b + z • tanV p a d = tanV p a c
  simp only [tanV,eq,inner]
  module

end
end Thomson.G260
#print axioms Thomson.G260.PosComb.corner
