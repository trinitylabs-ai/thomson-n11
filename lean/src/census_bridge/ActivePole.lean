import RadiusCover
import PairDotGeometry
import Mathlib

namespace Thomson.CoveringRadius
noncomputable section
private abbrev Dir := Fin 3 → ℝ

/-- At a farthest empty-cap pole of positive height, active tangent projections
have positive support in every tangent direction. Equality on the boundary of a
proposed closed semicircle is ruled out by the normalization of the perturbed pole. -/
theorem positive_active_projection (p : Configuration 11) (hs : OnUnitSphere p)
    (y v : Dir) (s : ℝ) (hs0 : 0<s) (hy : dot y y=1) (hv : dot v v=1)
    (ortho : dot y v=0) (at_y : ∀ i, dot y (p i) ≤ s)
    (best : ∀ q : Dir, dot q q=1 → ∃ i, s ≤ dot q (p i)) :
    ∃ i : Fin 11, dot y (p i)=s ∧ 0 < dot v (p i) := by
  classical
  by_contra h
  have bad : ∀ i : Fin 11, dot y (p i)=s → dot v (p i) ≤ 0 := by
    intro i hi
    by_contra! hn
    exact h ⟨i,hi,hn⟩
  let gap (i : Fin 11) : ℝ := if dot y (p i)<s then s-dot y (p i) else 1
  let un : (Finset.univ : Finset (Fin 11)).Nonempty := Finset.univ_nonempty
  let t := Finset.univ.inf' un gap
  have gt (i : Fin 11) : 0 < gap i := by
    unfold gap
    split_ifs with g
    · linarith
    · norm_num
  have tp : 0<t := by
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' un gap
    change 0 < Finset.univ.inf' un gap
    rw [hi]
    exact gt i
  have capv (i : Fin 11) : dot v (p i) ≤ 1 := by
    have vs : (∑ k : Fin 3, (v k)^2)=1 := by simpa [dot,pow_two] using hv
    exact (abs_le.mp (PairDot.abs_dot_le_one vs (hs i))).2
  have bound (i : Fin 11) : dot y (p i)+t*dot v (p i) ≤ s := by
    by_cases hi : dot y (p i)<s
    · have e : t ≤ gap i := Finset.inf'_le gap (Finset.mem_univ i)
      simp [gap,hi] at e
      have b := mul_le_mul_of_nonneg_left (capv i) tp.le
      linarith
    · have eq := le_antisymm (at_y i) (le_of_not_gt hi)
      have b := mul_nonpos_of_nonneg_of_nonpos tp.le (bad i eq)
      linarith
  let n := Real.sqrt (1+t^2)
  have n2 : n^2=1+t^2 := Real.sq_sqrt (by positivity)
  have n0 : 0 ≤ n := Real.sqrt_nonneg _
  have n1 : 1<n := by nlinarith [sq_pos_of_pos tp]
  let w : Dir := fun k => (y k + t*v k)/n
  have ww : dot w w = 1 := by
    have sum_sq : ∑ k : Fin 3, (y k+t*v k)^2 = 1+t^2 := by
      simp only [dot, Fin.sum_univ_three] at *
      linear_combination hy+2*t*ortho+t^2*hv
    have pwise (k : Fin 3) : w k*w k=(y k+t*v k)^2/n^2 := by dsimp [w]; ring
    simp only [dot,pwise,← Finset.sum_div,sum_sq]
    rw [← n2,div_self (by positivity)]
  obtain ⟨i,hi⟩ := best w ww
  have wx : dot w (p i) = (dot y (p i)+t*dot v (p i))/n := by
    simp only [dot,w,Fin.sum_univ_three]
    ring
  rw [wx] at hi
  have q := (le_div_iff₀ (lt_trans zero_lt_one n1)).mp hi
  have strict := mul_lt_mul_of_pos_left n1 hs0
  linarith [bound i]

theorem active_at_radius (p : Configuration 11) (hs : OnUnitSphere p) {r : ℝ}
    (hr : HasRadius p r) (h : 0 < Real.cos (r*Real.pi/180)) :
    ∃ y : Dir, dot y y=1 ∧
      (∀ i, dot y (p i) ≤ Real.cos (r*Real.pi/180)) ∧
      ∀ v : Dir, dot v v=1 → dot y v=0 →
        ∃ i, dot y (p i)=Real.cos (r*Real.pi/180) ∧ 0 < dot v (p i) := by
  obtain ⟨_,_,hb,y,hy,all⟩ := hr
  exact ⟨y,hy,all,fun v hv ho => positive_active_projection p hs y v _ h hy hv ho all hb⟩
end
end Thomson.CoveringRadius
#print axioms Thomson.CoveringRadius.positive_active_projection
#print axioms Thomson.CoveringRadius.active_at_radius
