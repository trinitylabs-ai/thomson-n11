import Deg78.Angle78
import familyA.PhysicalThree

/-! Gram inequalities used in the 18-face propagation trace.
All three corners are selected independently. No ordering of the archived
face is imposed, and no division by its area or by a side length is used. -/
namespace Thomson.Graph18
open DelaunayHandoff ThreePhysicalGraphs

noncomputable def h18 : ℝ := (6222/10000)^2

noncomputable def shifted (h x y z : ℝ) : ℝ :=
  (1-h)*(1+2*x*y*z-x^2-y^2-z^2)-2*h*(1-x)*(1-y)*(1-z)

theorem gram_bounds {p : Configuration 11} (hs : OnUnitSphere p) (i j k : Fin 11) :
    0 ≤ shifted 0 (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)) := by
  have g := Frame3D.gram_nonneg (p i) (p j) (p k)
    (Sectors.unit_dot hs i) (Sectors.unit_dot hs j) (Sectors.unit_dot hs k)
  unfold shifted
  linear_combination g

/-- Interpolate the unshifted Gram determinant and the zero determinant
of the projections to the supporting plane. -/
theorem shift_between {x y z s h : ℝ}
    (g : 0 ≤ shifted 0 x y z) (hs : 0 < s) (hh : h ≤ s^2)
    (e : ((1-x^2)*(1-y^2)-(z-x*y)^2)*(1-s^2) = 2*s^2*(1-x)*(1-y)*(1-z)) :
    0 ≤ shifted h x y z := by
  have he : s^2 * shifted h x y z = (s^2-h) * shifted 0 x y z := by
    unfold shifted
    linear_combination h * e
  apply nonneg_of_mul_nonneg_right _ (pow_pos hs 2)
  rw [he]
  exact mul_nonneg (sub_nonneg.mpr hh) g

theorem face_bounds {p : Configuration 11} {fs : List Face} (hp : physical p fs)
    {f : Face} (hf : f ∈ fs) {i j k : Fin 11}
    (hi : i=f.1 ∨ i=f.2.1 ∨ i=f.2.2) (hj : j=f.1 ∨ j=f.2.1 ∨ j=f.2.2)
    (hk : k=f.1 ∨ k=f.2.1 ∨ k=f.2.2) :
    2*h18-1 ≤ dot (p i) (p j) ∧
    0 ≤ shifted h18 (dot (p i) (p j)) (dot (p i) (p k)) (dot (p j) (p k)) := by
  obtain ⟨hs,_,supp,_,_,_,r,hr,hR⟩ := hp
  obtain ⟨n,hn,_,hb,hc,hu⟩ := supp f hf
  have plane (m : Fin 11) (hm : m=f.1 ∨ m=f.2.1 ∨ m=f.2.2) :
      dot n (p m) = dot n (p f.1) := by
    rcases hm with rfl | rfl | rfl
    · rfl
    · exact hb
    · exact hc
  have hcos : (6222/10000 : ℝ) ≤ Real.cos (r * Real.pi / 180) := by
    rcases hR.eq_or_lt with rfl | h
    · exact Degree9Const.cos_lb_radius
    · exact Degree9Const.cos_radius_ge hr.1 h
  have ht : (6222/10000 : ℝ) ≤ dot n (p i) := by
    rw [plane i hi]
    exact hcos.trans (DegreeHigh.height_ge hr hn hu)
  have hs0 : 0 < dot n (p i) := lt_of_lt_of_le (by norm_num) ht
  have hs2 : h18 ≤ dot n (p i)^2 := pow_le_pow_left₀ (by norm_num) ht 2
  have hj' := (plane j hj).trans (plane i hi).symm
  have hk' := (plane k hk).trans (plane i hi).symm
  constructor
  · have hpair := DegreeHigh.plane_pair_dot hs hn (rfl : dot n (p i) = dot n (p i)) hj'
    linarith only [hpair,hs2]
  · exact shift_between (gram_bounds hs i j k) hs0 hs2
      (Frame3D.gram_height (p i) (p j) (p k) n (Sectors.unit_dot hs i)
        (Sectors.unit_dot hs j) (Sectors.unit_dot hs k) hn hj' hk')

end Thomson.Graph18
#print axioms Thomson.Graph18.gram_bounds
#print axioms Thomson.Graph18.shift_between
#print axioms Thomson.Graph18.face_bounds
