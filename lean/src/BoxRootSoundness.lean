import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Generic, closed-ball Newton-root soundness.
The Lipschitz and finite-bound premises are explicit. This file does not
instantiate an N11 chart, derivative certificate or global theorem. -/

namespace ThomsonBoxRoot
open Set Metric Function
open scoped NNReal

section Metric
variable {E : Type*} [MetricSpace E]

theorem mapsTo_closedBall_of_center_shift (T : E → E) (c : E)
    (r eta : ℝ) (K : ℝ≥0) (hr : 0 ≤ r)
    (hLip : LipschitzOnWith K T (closedBall c r))
    (hshift : dist (T c) c ≤ eta) (hbudget : eta + (K : ℝ)*r ≤ r) :
    MapsTo T (closedBall c r) (closedBall c r) := by
  intro x hx
  have hc : c ∈ closedBall c r := mem_closedBall_self hr
  have hd : dist x c ≤ r := hx
  have hmul := mul_le_mul_of_nonneg_left hd K.coe_nonneg
  change dist (T x) c ≤ r
  calc
    dist (T x) c ≤ dist (T x) (T c) + dist (T c) c := dist_triangle _ _ _
    _ ≤ (K : ℝ)*dist x c + eta := add_le_add (hLip.dist_le_mul x hx c hc) hshift
    _ ≤ r := by linarith

variable [CompleteSpace E]

theorem closedBall_unique_fixedPoint (T : E → E) (c : E)
    (r eta : ℝ) (K : ℝ≥0) (hr : 0 ≤ r) (hK : K < 1)
    (hLip : LipschitzOnWith K T (closedBall c r))
    (hshift : dist (T c) c ≤ eta) (hbudget : eta + (K : ℝ)*r ≤ r) :
    ∃! x : E, x ∈ closedBall c r ∧ IsFixedPt T x := by
  have hmap := mapsTo_closedBall_of_center_shift T c r eta K hr hLip hshift hbudget
  have hcontract : ContractingWith K (hmap.restrict T (closedBall c r) (closedBall c r)) := by
    refine ⟨hK, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ (K : ℝ)*dist x.val y.val
    exact hLip.dist_le_mul x.val x.property y.val y.property
  obtain ⟨x, hx, hfix, -, -⟩ := ContractingWith.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hmap hcontract (mem_closedBall_self hr) (edist_ne_top _ _)
  refine ⟨x, ⟨hx, hfix⟩, ?_⟩
  intro y hy
  have hd := hLip.dist_le_mul y hy.1 x hx
  rw [hy.2.eq, hfix.eq] at hd
  have hk : (K : ℝ) < 1 := by exact_mod_cast hK
  have hzero : dist y x = 0 := by nlinarith [dist_nonneg (x := y) (y := x)]
  exact dist_eq_zero.mp hzero

end Metric

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def newtonMap (F : E → E) (R : E →L[ℝ] E) (x : E) : E := x-R (F x)

theorem newton_fixed_iff (F : E → E) (R : E →L[ℝ] E)
    (hinj : Injective R) (x : E) : IsFixedPt (newtonMap F R) x ↔ F x=0 := by
  change x-R (F x)=x ↔ F x=0
  constructor
  · intro h
    have hzero : R (F x)=0 := by
      calc
        R (F x)=x-(x-R (F x)) := by abel
        _=x-x := by rw [h]
        _=0 := sub_self _
    apply hinj
    simpa only [map_zero] using hzero
  · intro h
    simp [h]

variable [CompleteSpace E]

theorem closedBall_unique_root (F : E → E) (R : E →L[ℝ] E)
    (hinj : Injective R) (c : E) (r eta : ℝ) (K : ℝ≥0)
    (hr : 0 ≤ r) (hK : K < 1)
    (hLip : LipschitzOnWith K (newtonMap F R) (closedBall c r))
    (hshift : ‖R (F c)‖ ≤ eta) (hbudget : eta + (K : ℝ)*r ≤ r) :
    ∃! x : E, x ∈ closedBall c r ∧ F x=0 := by
  have hdist : dist (newtonMap F R c) c ≤ eta := by
    rw [dist_eq_norm]
    have heq : newtonMap F R c-c= -R (F c) := by unfold newtonMap; abel
    rw [heq, norm_neg]
    exact hshift
  obtain ⟨x, hx, huniq⟩ := closedBall_unique_fixedPoint
    (newtonMap F R) c r eta K hr hK hLip hdist hbudget
  refine ⟨x, ⟨hx.1, (newton_fixed_iff F R hinj x).mp hx.2⟩, ?_⟩
  intro y hy
  exact huniq y ⟨hy.1, (newton_fixed_iff F R hinj y).mpr hy.2⟩

end Normed

def closedCube {m : ℕ} (c : Fin m → ℝ) (r : ℝ) : Set (Fin m → ℝ) :=
  {x | ∀ i, |x i-c i| ≤ r}

theorem closedCube_eq_closedBall {m : ℕ} (c : Fin m → ℝ) (r : ℝ) (hr : 0 ≤ r) :
    closedCube c r=closedBall c r := by
  ext x
  simp only [closedCube, mem_setOf_eq, mem_closedBall, dist_pi_le_iff hr, Real.dist_eq]

theorem closedCube_unique_root {m : ℕ} (F : (Fin m → ℝ) → (Fin m → ℝ))
    (R : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (hinj : Injective R)
    (c : Fin m → ℝ) (r eta : ℝ) (K : ℝ≥0) (hr : 0 ≤ r) (hK : K < 1)
    (hLip : LipschitzOnWith K (newtonMap F R) (closedCube c r))
    (hshift : ‖R (F c)‖ ≤ eta) (hbudget : eta + (K : ℝ)*r ≤ r) :
    ∃! x : Fin m → ℝ, x ∈ closedCube c r ∧ F x=0 := by
  rw [closedCube_eq_closedBall c r hr] at hLip ⊢
  exact closedBall_unique_root F R hinj c r eta K hr hK hLip hshift hbudget

end ThomsonBoxRoot

#print axioms ThomsonBoxRoot.mapsTo_closedBall_of_center_shift
#print axioms ThomsonBoxRoot.closedBall_unique_fixedPoint
#print axioms ThomsonBoxRoot.newton_fixed_iff
#print axioms ThomsonBoxRoot.closedBall_unique_root
#print axioms ThomsonBoxRoot.closedCube_unique_root
#check @ThomsonBoxRoot.closedBall_unique_root
#check @ThomsonBoxRoot.closedCube_unique_root
