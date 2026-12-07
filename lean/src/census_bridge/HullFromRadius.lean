import RadiusCover
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

namespace Thomson.DelaunayHandoff.ActualSites
open scoped RealInnerProductSpace
open WithLp EuclideanSpace

/-- A finite set supporting every unit direction to height c contains the
closed radius-c ball in its convex hull. The proof uses the actual nearest
point of that compact hull. -/
theorem closed_ball_from_support {I E : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (p : I → E) (c : ℝ) (support : ∀ n : E, ‖n‖ = 1 → ∃ i, c ≤ ⟪n,p i⟫) :
    Metric.closedBall (0:E) c ⊆ convexHull ℝ (Set.range p) := by
  intro x hx
  have bound : ‖x‖ ≤ c := by simpa [Metric.mem_closedBall] using hx
  let K := convexHull ℝ (Set.range p)
  have site (i : I) : p i ∈ K := subset_convexHull ℝ _ ⟨i,rfl⟩
  have compactK : IsCompact K := (Set.finite_range p).isCompact_convexHull ℝ
  have cv : Convex ℝ K := convex_convexHull ℝ _
  by_contra outside
  obtain ⟨v,hv,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨p (Classical.arbitrary I),site _⟩ compactK.isComplete cv x
  have nz : x-v ≠ 0 := fun h => outside ((sub_eq_zero.mp h).symm ▸ hv)
  have nr : 0 < ‖x-v‖ := norm_pos_iff.mpr nz
  have unit : ‖(‖x-v‖⁻¹:ℝ) • (x-v)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos nr,inv_mul_cancel₀ nr.ne']
  obtain ⟨i,hi⟩ := support _ unit
  rw [real_inner_smul_left] at hi
  have projected := (norm_eq_iInf_iff_real_inner_le_zero cv hv).mp hmin (p i) (site i)
  rw [inner_sub_right] at projected
  have delta : ⟪x-v,x⟫-⟪x-v,v⟫ = ‖x-v‖^2 := by
    rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  have le : ‖x-v‖*c ≤ ⟪x-v,p i⟫ := by
    calc
      _ ≤ ‖x-v‖ * (‖x-v‖⁻¹ * ⟪x-v,p i⟫) := mul_le_mul_of_nonneg_left hi nr.le
      _ = _ := by field_simp [nr.ne']
  have upper := (real_inner_le_norm (x-v) x).trans (mul_le_mul_of_nonneg_left bound nr.le)
  nlinarith only [le,upper,projected,delta,sq_pos_of_pos nr]

/-- Same support predicate and same eleven sites as the physical covering-radius certificate. -/
theorem physical_hull_contains {p : Configuration 11} {r : ℝ}
    (rad : CoveringRadius.HasRadius p r) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.cos (r*Real.pi/180)) ⊆
      convexHull ℝ (Set.range (fun i => (toLp 2 (p i) : EuclideanSpace ℝ (Fin 3)))) := by
  apply closed_ball_from_support
  intro n hn
  have link (v w : EuclideanSpace ℝ (Fin 3)) :
      ⟪v,w⟫ = dot (ofLp v) (ofLp w) := by
    calc
      _ = dotProduct (ofLp w) (star (ofLp v)) := rfl
      _ = _ := by
        unfold dotProduct dot
        apply Finset.sum_congr rfl
        intro i _
        change (ofLp w) i * (ofLp v) i = (ofLp v) i * (ofLp w) i
        exact mul_comm _ _
  have h : dot (ofLp n) (ofLp n) = 1 := by
    rw [←link, real_inner_self_eq_norm_sq,hn,one_pow]
  obtain ⟨i,hi⟩ := rad.2.2.1 _ h
  exact ⟨i, by simpa only [link,ofLp_toLp] using hi⟩

end Thomson.DelaunayHandoff.ActualSites
#print axioms Thomson.DelaunayHandoff.ActualSites.physical_hull_contains
