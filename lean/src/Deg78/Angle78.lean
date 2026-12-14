import RadiusCover
import census_bridge.triangulation.Core
import census_bridge.BoundaryRegistration
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib
/-! # Degree 9 exclusion (assembled). Claude, 2026-12-10.
Parts: AngleArc (planar arcs), Frame3D (tangent frame, nondegeneracy, Gram/height identity),
Degree10Core (`plane_pair_dot`, `height_ge`), Sectors (angle sum at a site ≤ 2π),
Degree9Const (trig constants, gap inequalities), Degree9 (counting and contradiction).
No `sorry`, no `native_decide`, no new axioms. -/


/-!
# Angle sums of disjoint sectors (pure real / planar part)

Claude, 2026-12-10. Ingredients for the degree-9 angle sum: pairwise disjoint planar sectors around a
point have total opening angle at most `2π`. No `sorry`, no `native_decide`, no new axioms.
-/

section AngleArcSec
open MeasureTheory Set Real

namespace Thomson.AngleArc

/-- Pairwise disjoint open subintervals of `(a, a + L)` have total length at most `L`. -/
theorem sum_le_of_disjoint_Ioo {ι : Type*} (S : Finset ι) (a L : ℝ) (hL : 0 ≤ L)
    (α γ : ι → ℝ) (hγ : ∀ g ∈ S, 0 ≤ γ g)
    (hsub : ∀ g ∈ S, Ioo (α g) (α g + γ g) ⊆ Ioo a (a + L))
    (hdisj : ∀ g ∈ S, ∀ h ∈ S, g ≠ h →
      Disjoint (Ioo (α g) (α g + γ g)) (Ioo (α h) (α h + γ h))) :
    ∑ g ∈ S, γ g ≤ L := by
  have hU : volume (⋃ g ∈ S, Ioo (α g) (α g + γ g)) =
      ∑ g ∈ S, volume (Ioo (α g) (α g + γ g)) :=
    measure_biUnion_finset (fun g hg h hh hne => hdisj g hg h hh hne)
      (fun _ _ => measurableSet_Ioo)
  have hle : volume (⋃ g ∈ S, Ioo (α g) (α g + γ g)) ≤ volume (Ioo a (a + L)) :=
    measure_mono (iUnion₂_subset hsub)
  rw [hU] at hle
  simp only [Real.volume_Ioo, add_sub_cancel_left] at hle
  rw [← ENNReal.ofReal_sum_of_nonneg hγ] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp hle

/-- Arcs of a `2π`-periodic parametrisation lying in pairwise disjoint sets: total length `≤ 2π`.
All start angles are taken in `[α f₀, α f₀ + 2π)` for one member `f₀`. -/
theorem arcs_sum_le {ι β : Type*} (S : Finset ι) (d : ℝ → β) (hd : ∀ t, d (t + 2 * π) = d t)
    (C : ι → Set β) (α γ : ι → ℝ) (f₀ : ι) (hf₀ : f₀ ∈ S)
    (hα : ∀ g ∈ S, α f₀ ≤ α g ∧ α g < α f₀ + 2 * π)
    (hγ : ∀ g ∈ S, 0 < γ g ∧ γ g ≤ 2 * π)
    (harc : ∀ g ∈ S, ∀ t ∈ Ioo (α g) (α g + γ g), d t ∈ C g)
    (hdisj : ∀ g ∈ S, ∀ h ∈ S, g ≠ h → Disjoint (C g) (C h)) :
    ∑ g ∈ S, γ g ≤ 2 * π := by
  have fit : ∀ g ∈ S, α g + γ g ≤ α f₀ + 2 * π := by
    intro g hg
    by_cases hgf : g = f₀
    · subst hgf; linarith [(hγ g hg).2]
    by_contra H0
    have H := not_le.mp H0
    set m := min (γ f₀) (α g + γ g - (α f₀ + 2 * π)) with hm
    have hm0 : 0 < m := lt_min (hγ f₀ hf₀).1 (by linarith)
    have hm1 : m ≤ γ f₀ := min_le_left _ _
    have hm2 : m ≤ α g + γ g - (α f₀ + 2 * π) := min_le_right _ _
    set t := α f₀ + 2 * π + m / 2 with htdef
    have ht1 : t ∈ Ioo (α g) (α g + γ g) := ⟨by linarith [(hα g hg).2], by linarith⟩
    have ht2 : t - 2 * π ∈ Ioo (α f₀) (α f₀ + γ f₀) := ⟨by linarith, by linarith⟩
    have e : d t = d (t - 2 * π) := by rw [← hd (t - 2 * π), sub_add_cancel]
    exact Set.disjoint_left.mp (hdisj g hg f₀ hf₀ hgf) (harc g hg t ht1)
      (e ▸ harc f₀ hf₀ _ ht2)
  refine sum_le_of_disjoint_Ioo S (α f₀) (2 * π) Real.two_pi_pos.le α γ
    (fun g hg => (hγ g hg).1.le) ?_ ?_
  · intro g hg x hx
    exact ⟨lt_of_le_of_lt (hα g hg).1 hx.1, lt_of_lt_of_le hx.2 (fit g hg)⟩
  · intro g hg h hh hne
    exact Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (hdisj g hg h hh hne) (harc g hg x hx) (harc h hh x hy)

/-- Sine rule for directions: inside an opening `γ ∈ (0, π)` a direction is a positive
combination of the two bounding directions. -/
theorem dir_mem_cone (α γ φ : ℝ) (hγ0 : 0 < γ) (hγπ : γ < π) (hφ0 : 0 < φ) (hφγ : φ < γ) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧
      Real.cos (α + φ) = s * Real.cos α + t * Real.cos (α + γ) ∧
      Real.sin (α + φ) = s * Real.sin α + t * Real.sin (α + γ) := by
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγπ
  refine ⟨Real.sin (γ - φ) / Real.sin γ, Real.sin φ / Real.sin γ,
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hsγ,
    div_pos (Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)) hsγ, ?_, ?_⟩
  · have e : Real.sin γ * Real.cos (α + φ) =
        Real.sin (γ - φ) * Real.cos α + Real.sin φ * Real.cos (α + γ) := by
      simp only [Real.cos_add, Real.sin_sub]; ring
    field_simp
    linear_combination e
  · have e : Real.sin γ * Real.sin (α + φ) =
        Real.sin (γ - φ) * Real.sin α + Real.sin φ * Real.sin (α + γ) := by
      simp only [Real.sin_add, Real.sin_sub, Real.cos_add]; ring
    field_simp
    linear_combination e

/-- Start angle of a planar vector, normalised into `[α₀, α₀ + 2π)`. -/
noncomputable def startAngle (α₀ u1 u2 : ℝ) : ℝ :=
  toIcoMod Real.two_pi_pos α₀ (Complex.arg ⟨u1, u2⟩)

/-- Unsigned angle between two planar vectors. -/
noncomputable def gapAngle (u1 u2 w1 w2 : ℝ) : ℝ :=
  Real.arccos ((u1 * w1 + u2 * w2) / (√(u1 ^ 2 + u2 ^ 2) * √(w1 ^ 2 + w2 ^ 2)))

/-- For a positively oriented pair `(u, w)`, the directions strictly between them are positive
combinations of `u` and `w`, the opening lies in `(0, π)`, and the start angle lies in
`[α₀, α₀ + 2π)`. -/
theorem vec_arc (α₀ u1 u2 w1 w2 : ℝ) (hx : 0 < u1 * w2 - u2 * w1) :
    0 < gapAngle u1 u2 w1 w2 ∧ gapAngle u1 u2 w1 w2 < π ∧
    startAngle α₀ u1 u2 ∈ Ico α₀ (α₀ + 2 * π) ∧
    ∀ t ∈ Ioo (startAngle α₀ u1 u2) (startAngle α₀ u1 u2 + gapAngle u1 u2 w1 w2),
      ∃ s r : ℝ, 0 < s ∧ 0 < r ∧
        Real.cos t = s * u1 + r * w1 ∧ Real.sin t = s * u2 + r * w2 := by
  have lag : (u1 * w1 + u2 * w2) ^ 2 + (u1 * w2 - u2 * w1) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by ring
  have hprod : 0 < (u1 ^ 2 + u2 ^ 2) * (w1 ^ 2 + w2 ^ 2) := by nlinarith [sq_nonneg (u1 * w1 + u2 * w2)]
  have hu : 0 < u1 ^ 2 + u2 ^ 2 := by
    by_contra h0'; have h := not_lt.mp h0'
    have h0 : u1 ^ 2 + u2 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, zero_mul] at hprod; exact lt_irrefl _ hprod
  have hw : 0 < w1 ^ 2 + w2 ^ 2 := by
    by_contra h0'; have h := not_lt.mp h0'
    have h0 : w1 ^ 2 + w2 ^ 2 = 0 := le_antisymm h (by positivity)
    rw [h0, mul_zero] at hprod; exact lt_irrefl _ hprod
  set ru := √(u1 ^ 2 + u2 ^ 2) with hru
  set rw' := √(w1 ^ 2 + w2 ^ 2) with hrw
  have hru0 : 0 < ru := Real.sqrt_pos.mpr hu
  have hrw0 : 0 < rw' := Real.sqrt_pos.mpr hw
  have hru2 : ru ^ 2 = u1 ^ 2 + u2 ^ 2 := Real.sq_sqrt hu.le
  have hrw2 : rw' ^ 2 = w1 ^ 2 + w2 ^ 2 := Real.sq_sqrt hw.le
  set c := (u1 * w1 + u2 * w2) / (ru * rw') with hc
  have hone : 1 - c ^ 2 = ((u1 * w2 - u2 * w1) / (ru * rw')) ^ 2 := by
    rw [hc, div_pow, div_pow, mul_pow, hru2, hrw2]
    field_simp
    linear_combination -lag
  have hc2 : c ^ 2 < 1 := by
    have : 0 < ((u1 * w2 - u2 * w1) / (ru * rw')) ^ 2 := by positivity
    linarith
  have hcabs : |c| < 1 := (sq_lt_one_iff_abs_lt_one c).mp hc2
  have hcl : -1 < c := (abs_lt.mp hcabs).1
  have hcr : c < 1 := (abs_lt.mp hcabs).2
  have hγdef : gapAngle u1 u2 w1 w2 = Real.arccos c := rfl
  have hcosγ : Real.cos (gapAngle u1 u2 w1 w2) = c := by
    rw [hγdef]; exact Real.cos_arccos hcl.le hcr.le
  have hsinγ : Real.sin (gapAngle u1 u2 w1 w2) = (u1 * w2 - u2 * w1) / (ru * rw') := by
    rw [hγdef, Real.sin_arccos, hone]
    exact Real.sqrt_sq (by positivity)
  have hγ0 : 0 < gapAngle u1 u2 w1 w2 := by rw [hγdef]; exact Real.arccos_pos.mpr hcr
  have hγπ : gapAngle u1 u2 w1 w2 < π := by rw [hγdef]; exact Real.arccos_lt_pi.mpr hcl
  -- the start angle
  have hz : (⟨u1, u2⟩ : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.zero_re, Complex.zero_im] at h1 h2
    rw [h1, h2] at hu; norm_num at hu
  have hnorm : ‖(⟨u1, u2⟩ : ℂ)‖ = ru := by
    rw [Complex.norm_def, Complex.normSq_mk, hru]; congr 1; ring
  set θ := startAngle α₀ u1 u2 with hθ
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ = Complex.arg ⟨u1, u2⟩ - n * (2 * π) :=
    ⟨toIcoDiv Real.two_pi_pos α₀ (Complex.arg ⟨u1, u2⟩), by
      rw [hθ, startAngle]
      linarith [self_sub_toIcoMod_eq_mul Real.two_pi_pos α₀ (Complex.arg ⟨u1, u2⟩)]⟩
  have hcosθ : Real.cos θ = u1 / ru := by
    rw [hn, Real.cos_sub_int_mul_two_pi, Complex.cos_arg hz, hnorm]
  have hsinθ : Real.sin θ = u2 / ru := by
    rw [hn, Real.sin_sub_int_mul_two_pi, Complex.sin_arg, hnorm]
  have hθmem : θ ∈ Ico α₀ (α₀ + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos α₀ _
  -- the end direction
  have hn1 : u1 * (u1 * w1 + u2 * w2) - u2 * (u1 * w2 - u2 * w1) = w1 * ru ^ 2 := by
    rw [hru2]; ring
  have hn2 : u2 * (u1 * w1 + u2 * w2) + u1 * (u1 * w2 - u2 * w1) = w2 * ru ^ 2 := by
    rw [hru2]; ring
  have hcosend : Real.cos (θ + gapAngle u1 u2 w1 w2) = w1 / rw' := by
    rw [Real.cos_add, hcosθ, hsinθ, hcosγ, hsinγ, hc]
    have e : u1 / ru * ((u1 * w1 + u2 * w2) / (ru * rw')) -
        u2 / ru * ((u1 * w2 - u2 * w1) / (ru * rw')) =
        (u1 * (u1 * w1 + u2 * w2) - u2 * (u1 * w2 - u2 * w1)) / (ru ^ 2 * rw') := by
      field_simp
    rw [e, hn1]
    field_simp
  have hsinend : Real.sin (θ + gapAngle u1 u2 w1 w2) = w2 / rw' := by
    rw [Real.sin_add, hcosθ, hsinθ, hcosγ, hsinγ, hc]
    have e : u2 / ru * ((u1 * w1 + u2 * w2) / (ru * rw')) +
        u1 / ru * ((u1 * w2 - u2 * w1) / (ru * rw')) =
        (u2 * (u1 * w1 + u2 * w2) + u1 * (u1 * w2 - u2 * w1)) / (ru ^ 2 * rw') := by
      field_simp
    rw [e, hn2]
    field_simp
  refine ⟨hγ0, hγπ, hθmem, ?_⟩
  intro t ht
  obtain ⟨s, r, hs, hr, h1, h2⟩ :=
    dir_mem_cone θ (gapAngle u1 u2 w1 w2) (t - θ) hγ0 hγπ (by linarith [ht.1]) (by linarith [ht.2])
  rw [show θ + (t - θ) = t by ring] at h1 h2
  refine ⟨s / ru, r / rw', div_pos hs hru0, div_pos hr hrw0, ?_, ?_⟩
  · rw [h1, hcosθ, hcosend]; ring
  · rw [h2, hsinθ, hsinend]; ring

end Thomson.AngleArc
end AngleArcSec



/-!
# Tangent-plane frame at a site, and nondegeneracy of supporting faces

Claude, 2026-12-10. Generated by `tools/gen_frame.py`; every `linear_combination` certificate was
checked with sympy before generation. No `sorry`, no `native_decide`, no new axioms.
-/

namespace Thomson.Frame3D

/-- First frame vector: the component of `A` orthogonal to `P`. -/
def e1 (P A : Fin 3 → ℝ) : Fin 3 → ℝ := fun k => A k - dot P A * P k

/-- Second frame vector: `P × A`. -/
def e2 (P A : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => P 1 * A 2 - P 2 * A 1
  | 1 => P 2 * A 0 - P 0 * A 2
  | 2 => P 0 * A 1 - P 1 * A 0

/-- `det [P, a, b] = P · (a × b)`. -/
def det3 (P a b : Fin 3 → ℝ) : ℝ :=
  P 0 * (a 1 * b 2 - a 2 * b 1) + P 1 * (a 2 * b 0 - a 0 * b 2) + P 2 * (a 0 * b 1 - a 1 * b 0)

theorem frame_dot (P A x y : Fin 3 → ℝ) (hP : dot P P = 1) (hA : dot A A = 1) :
    dot x (e1 P A) * dot y (e1 P A) + dot x (e2 P A) * dot y (e2 P A) =
      (1 - dot P A ^ 2) * (dot x y - dot x P * dot y P) := by
  simp only [dot, Fin.sum_univ_three, e1, e2] at hP hA ⊢
  linear_combination (-(A 0)^2*(x 0)*(y 0) + (A 0)^2*(x 1)*(y 1) + (A 0)^2*(x 2)*(y 2) - (A 0)*(A 1)*(x 0)*(y 1) - (A 0)*(A 1)*(x 1)*(y 0) - (A 0)*(A 2)*(x 0)*(y 2) - (A 0)*(A 2)*(x 2)*(y 0) + (A 1)^2*(x 2)*(y 2) - (A 1)*(A 2)*(x 1)*(y 2) - (A 1)*(A 2)*(x 2)*(y 1) + (A 2)^2*(x 1)*(y 1) + (x 0)*(y 0)) * hP + (-(P 0)*(P 1)*(x 0)*(y 1) - (P 0)*(P 1)*(x 1)*(y 0) - (P 0)*(P 2)*(x 0)*(y 2) - (P 0)*(P 2)*(x 2)*(y 0) + (P 1)^2*(x 0)*(y 0) - (P 1)^2*(x 1)*(y 1) - (P 1)*(P 2)*(x 1)*(y 2) - (P 1)*(P 2)*(x 2)*(y 1) + (P 2)^2*(x 0)*(y 0) - (P 2)^2*(x 2)*(y 2) + (x 1)*(y 1) + (x 2)*(y 2)) * hA

theorem frame_cross (P A a b : Fin 3 → ℝ) (hP : dot P P = 1) (hA : dot A A = 1) :
    dot a (e1 P A) * dot b (e2 P A) - dot a (e2 P A) * dot b (e1 P A) =
      (1 - dot P A ^ 2) * det3 P a b := by
  simp only [dot, Fin.sum_univ_three, e1, e2, det3] at hP hA ⊢
  linear_combination ((A 0)^2*(P 0)*(a 1)*(b 2) - (A 0)^2*(P 0)*(a 2)*(b 1) - (A 0)*(A 1)*(P 0)*(a 0)*(b 2) + (A 0)*(A 1)*(P 0)*(a 2)*(b 0) + (A 0)*(A 1)*(P 1)*(a 1)*(b 2) - (A 0)*(A 1)*(P 1)*(a 2)*(b 1) + (A 0)*(A 2)*(P 0)*(a 0)*(b 1) - (A 0)*(A 2)*(P 0)*(a 1)*(b 0) + (A 0)*(A 2)*(P 2)*(a 1)*(b 2) - (A 0)*(A 2)*(P 2)*(a 2)*(b 1) - (A 1)^2*(P 1)*(a 0)*(b 2) + (A 1)^2*(P 1)*(a 2)*(b 0) + (A 1)*(A 2)*(P 1)*(a 0)*(b 1) - (A 1)*(A 2)*(P 1)*(a 1)*(b 0) - (A 1)*(A 2)*(P 2)*(a 0)*(b 2) + (A 1)*(A 2)*(P 2)*(a 2)*(b 0) + (A 2)^2*(P 2)*(a 0)*(b 1) - (A 2)^2*(P 2)*(a 1)*(b 0)) * hP + ((P 0)*(a 1)*(b 2) - (P 0)*(a 2)*(b 1) - (P 1)*(a 0)*(b 2) + (P 1)*(a 2)*(b 0) + (P 2)*(a 0)*(b 1) - (P 2)*(a 1)*(b 0)) * hA

theorem frame_e1_P (P A : Fin 3 → ℝ) (hP : dot P P = 1) : dot P (e1 P A) = 0 := by
  simp only [dot, Fin.sum_univ_three, e1] at hP ⊢
  linear_combination (-(A 0)*(P 0) - (A 1)*(P 1) - (A 2)*(P 2)) * hP

theorem frame_e2_P (P A : Fin 3 → ℝ) : dot P (e2 P A) = 0 := by
  simp only [dot, Fin.sum_univ_three, e2]
  ring

/-- A vector with zero frame coordinates is a multiple of `P`. -/
theorem eq_of_frame_zero (P A v : Fin 3 → ℝ) (hP : dot P P = 1) (hA : dot A A = 1)
    (hρ : 0 < 1 - dot P A ^ 2) (h1 : dot v (e1 P A) = 0) (h2 : dot v (e2 P A) = 0) :
    ∀ k, v k = dot v P * P k := by
  have hf := frame_dot P A v v hP hA
  rw [h1, h2] at hf
  have hvv : dot v v = dot v P ^ 2 := by
    have : (1 - dot P A ^ 2) * (dot v v - dot v P * dot v P) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  set μ := dot v P with hμ
  have hsum : (v 0 - μ * P 0) ^ 2 + (v 1 - μ * P 1) ^ 2 + (v 2 - μ * P 2) ^ 2 = 0 := by
    have e1' : dot v v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by simp [dot, Fin.sum_univ_three]
    have e2' : μ = v 0 * P 0 + v 1 * P 1 + v 2 * P 2 := by simp [hμ, dot, Fin.sum_univ_three]
    have e3' : P 0 * P 0 + P 1 * P 1 + P 2 * P 2 = 1 := by simpa [dot, Fin.sum_univ_three] using hP
    linear_combination (-1 : ℝ) * e1' + hvv + μ ^ 2 * e3' + 2 * μ * e2'
  have h0 : v 0 - μ * P 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by
    nlinarith [sq_nonneg (v 0 - μ * P 0), sq_nonneg (v 1 - μ * P 1), sq_nonneg (v 2 - μ * P 2)])
  have h1' : v 1 - μ * P 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by
    nlinarith [sq_nonneg (v 0 - μ * P 0), sq_nonneg (v 1 - μ * P 1), sq_nonneg (v 2 - μ * P 2)])
  have h2' : v 2 - μ * P 2 = 0 := (pow_eq_zero_iff two_ne_zero).mp (by
    nlinarith [sq_nonneg (v 0 - μ * P 0), sq_nonneg (v 1 - μ * P 1), sq_nonneg (v 2 - μ * P 2)])
  intro k
  match k with
  | 0 => linarith
  | 1 => linarith
  | 2 => linarith

/-- Scalar form: three distinct unit vectors on a common plane `n · x = σ > 0` are independent. -/
theorem det_ne_zero_scalar (P0 P1 P2 a0 a1 a2 b0 b1 b2 n0 n1 n2 : ℝ)
    (hP : P0 * P0 + P1 * P1 + P2 * P2 = 1) (ha : a0 * a0 + a1 * a1 + a2 * a2 = 1) (hb : b0 * b0 + b1 * b1 + b2 * b2 = 1)
    (hn : n0 * n0 + n1 * n1 + n2 * n2 = 1) (hσ : 0 < n0 * P0 + n1 * P1 + n2 * P2)
    (hna : n0 * a0 + n1 * a1 + n2 * a2 = n0 * P0 + n1 * P1 + n2 * P2) (hnb : n0 * b0 + n1 * b1 + n2 * b2 = n0 * P0 + n1 * P1 + n2 * P2)
    (hu : P0 * a0 + P1 * a1 + P2 * a2 < 1) (hv : P0 * b0 + P1 * b1 + P2 * b2 < 1) (hw : a0 * b0 + a1 * b1 + a2 * b2 < 1) :
    P0 * (a1 * b2 - a2 * b1) + P1 * (a2 * b0 - a0 * b2) + P2 * (a0 * b1 - a1 * b0) ≠ 0 := by
  intro hD
  have hN0 : (-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2) = n0*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (-P1*a2 + P1*b2 + P2*a1 - P2*b1 - a1*b2 + a2*b1) * hn + (P1*n2 - P2*n1 - b1*n2 + b2*n1) * hna + (-P1*n2 + P2*n1 + a1*n2 - a2*n1) * hnb
  have hN1 : -(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2) = n1*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (P0*a2 - P0*b2 - P2*a0 + P2*b0 + a0*b2 - a2*b0) * hn + (-P0*n2 + P2*n0 + b0*n2 - b2*n0) * hna + (P0*n2 - P2*n0 - a0*n2 + a2*n0) * hnb
  have hN2 : (-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1) = n2*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (-P0*a1 + P0*b1 + P1*a0 - P1*b0 - a0*b1 + a1*b0) * hn + (P0*n1 - P1*n0 - b0*n1 + b1*n0) * hna + (-P0*n1 + P1*n0 + a0*n1 - a1*n0) * hnb
  have hDk : P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0) = (P0*n0 + P1*n1 + P2*n2)*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (P0) * hN0 + (P1) * hN1 + (P2) * hN2
  have hNN : ((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))^2 + (-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2))^2 + ((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2))^2 = (n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1)))^2 := by linear_combination (P0*a1*n0*n2 - P0*a2*n0*n1 - P0*b1*n0*n2 + P0*b2*n0*n1 - P1*a0*n0*n2 + P1*a2*n0^2 + P1*a2 + P1*b0*n0*n2 - P1*b2*n0^2 - P1*b2 + P2*a0*n0*n1 - P2*a1*n0^2 - P2*a1 - P2*b0*n0*n1 + P2*b1*n0^2 + P2*b1 + a0*b1*n0*n2 - a0*b2*n0*n1 - a1*b0*n0*n2 + a1*b2*n0^2 + a1*b2 + a2*b0*n0*n1 - a2*b1*n0^2 - a2*b1) * hN0 + (P0*a1*n1*n2 - P0*a2*n1^2 - P0*a2 - P0*b1*n1*n2 + P0*b2*n1^2 + P0*b2 - P1*a0*n1*n2 + P1*a2*n0*n1 + P1*b0*n1*n2 - P1*b2*n0*n1 + P2*a0*n1^2 + P2*a0 - P2*a1*n0*n1 - P2*b0*n1^2 - P2*b0 + P2*b1*n0*n1 + a0*b1*n1*n2 - a0*b2*n1^2 - a0*b2 - a1*b0*n1*n2 + a1*b2*n0*n1 + a2*b0*n1^2 + a2*b0 - a2*b1*n0*n1) * hN1 + (P0*a1*n2^2 + P0*a1 - P0*a2*n1*n2 - P0*b1*n2^2 - P0*b1 + P0*b2*n1*n2 - P1*a0*n2^2 - P1*a0 + P1*a2*n0*n2 + P1*b0*n2^2 + P1*b0 - P1*b2*n0*n2 + P2*a0*n1*n2 - P2*a1*n0*n2 - P2*b0*n1*n2 + P2*b1*n0*n2 + a0*b1*n2^2 + a0*b1 - a0*b2*n1*n2 - a1*b0*n2^2 - a1*b0 + a1*b2*n0*n2 + a2*b0*n1*n2 - a2*b1*n0*n2) * hN2 + (P0^2*a1^2*n2^2 - 2*P0^2*a1*a2*n1*n2 - 2*P0^2*a1*b1*n2^2 + 2*P0^2*a1*b2*n1*n2 + P0^2*a2^2*n1^2 + 2*P0^2*a2*b1*n1*n2 - 2*P0^2*a2*b2*n1^2 + P0^2*b1^2*n2^2 - 2*P0^2*b1*b2*n1*n2 + P0^2*b2^2*n1^2 - 2*P0*P1*a0*a1*n2^2 + 2*P0*P1*a0*a2*n1*n2 + 2*P0*P1*a0*b1*n2^2 - 2*P0*P1*a0*b2*n1*n2 + 2*P0*P1*a1*a2*n0*n2 + 2*P0*P1*a1*b0*n2^2 - 2*P0*P1*a1*b2*n0*n2 - 2*P0*P1*a2^2*n0*n1 - 2*P0*P1*a2*b0*n1*n2 - 2*P0*P1*a2*b1*n0*n2 + 4*P0*P1*a2*b2*n0*n1 - 2*P0*P1*b0*b1*n2^2 + 2*P0*P1*b0*b2*n1*n2 + 2*P0*P1*b1*b2*n0*n2 - 2*P0*P1*b2^2*n0*n1 + 2*P0*P2*a0*a1*n1*n2 - 2*P0*P2*a0*a2*n1^2 - 2*P0*P2*a0*b1*n1*n2 + 2*P0*P2*a0*b2*n1^2 - 2*P0*P2*a1^2*n0*n2 + 2*P0*P2*a1*a2*n0*n1 - 2*P0*P2*a1*b0*n1*n2 + 4*P0*P2*a1*b1*n0*n2 - 2*P0*P2*a1*b2*n0*n1 + 2*P0*P2*a2*b0*n1^2 - 2*P0*P2*a2*b1*n0*n1 + 2*P0*P2*b0*b1*n1*n2 - 2*P0*P2*b0*b2*n1^2 - 2*P0*P2*b1^2*n0*n2 + 2*P0*P2*b1*b2*n0*n1 + 2*P0*a0*a1*b1*n2^2 - 2*P0*a0*a1*b2*n1*n2 - 2*P0*a0*a2*b1*n1*n2 + 2*P0*a0*a2*b2*n1^2 - 2*P0*a0*b1^2*n2^2 + 4*P0*a0*b1*b2*n1*n2 - 2*P0*a0*b2^2*n1^2 - 2*P0*a1^2*b0*n2^2 + 2*P0*a1^2*b2*n0*n2 + 4*P0*a1*a2*b0*n1*n2 - 2*P0*a1*a2*b1*n0*n2 - 2*P0*a1*a2*b2*n0*n1 + 2*P0*a1*b0*b1*n2^2 - 2*P0*a1*b0*b2*n1*n2 - 2*P0*a1*b1*b2*n0*n2 + 2*P0*a1*b2^2*n0*n1 - 2*P0*a2^2*b0*n1^2 + 2*P0*a2^2*b1*n0*n1 - 2*P0*a2*b0*b1*n1*n2 + 2*P0*a2*b0*b2*n1^2 + 2*P0*a2*b1^2*n0*n2 - 2*P0*a2*b1*b2*n0*n1 + P1^2*a0^2*n2^2 - 2*P1^2*a0*a2*n0*n2 - 2*P1^2*a0*b0*n2^2 + 2*P1^2*a0*b2*n0*n2 + P1^2*a2^2*n0^2 + 2*P1^2*a2*b0*n0*n2 - 2*P1^2*a2*b2*n0^2 + P1^2*b0^2*n2^2 - 2*P1^2*b0*b2*n0*n2 + P1^2*b2^2*n0^2 - 2*P1*P2*a0^2*n1*n2 + 2*P1*P2*a0*a1*n0*n2 + 2*P1*P2*a0*a2*n0*n1 + 4*P1*P2*a0*b0*n1*n2 - 2*P1*P2*a0*b1*n0*n2 - 2*P1*P2*a0*b2*n0*n1 - 2*P1*P2*a1*a2*n0^2 - 2*P1*P2*a1*b0*n0*n2 + 2*P1*P2*a1*b2*n0^2 - 2*P1*P2*a2*b0*n0*n1 + 2*P1*P2*a2*b1*n0^2 - 2*P1*P2*b0^2*n1*n2 + 2*P1*P2*b0*b1*n0*n2 + 2*P1*P2*b0*b2*n0*n1 - 2*P1*P2*b1*b2*n0^2 - 2*P1*a0^2*b1*n2^2 + 2*P1*a0^2*b2*n1*n2 + 2*P1*a0*a1*b0*n2^2 - 2*P1*a0*a1*b2*n0*n2 - 2*P1*a0*a2*b0*n1*n2 + 4*P1*a0*a2*b1*n0*n2 - 2*P1*a0*a2*b2*n0*n1 + 2*P1*a0*b0*b1*n2^2 - 2*P1*a0*b0*b2*n1*n2 - 2*P1*a0*b1*b2*n0*n2 + 2*P1*a0*b2^2*n0*n1 - 2*P1*a1*a2*b0*n0*n2 + 2*P1*a1*a2*b2*n0^2 - 2*P1*a1*b0^2*n2^2 + 4*P1*a1*b0*b2*n0*n2 - 2*P1*a1*b2^2*n0^2 + 2*P1*a2^2*b0*n0*n1 - 2*P1*a2^2*b1*n0^2 + 2*P1*a2*b0^2*n1*n2 - 2*P1*a2*b0*b1*n0*n2 - 2*P1*a2*b0*b2*n0*n1 + 2*P1*a2*b1*b2*n0^2 + P2^2*a0^2*n1^2 - 2*P2^2*a0*a1*n0*n1 - 2*P2^2*a0*b0*n1^2 + 2*P2^2*a0*b1*n0*n1 + P2^2*a1^2*n0^2 + 2*P2^2*a1*b0*n0*n1 - 2*P2^2*a1*b1*n0^2 + P2^2*b0^2*n1^2 - 2*P2^2*b0*b1*n0*n1 + P2^2*b1^2*n0^2 + 2*P2*a0^2*b1*n1*n2 - 2*P2*a0^2*b2*n1^2 - 2*P2*a0*a1*b0*n1*n2 - 2*P2*a0*a1*b1*n0*n2 + 4*P2*a0*a1*b2*n0*n1 + 2*P2*a0*a2*b0*n1^2 - 2*P2*a0*a2*b1*n0*n1 - 2*P2*a0*b0*b1*n1*n2 + 2*P2*a0*b0*b2*n1^2 + 2*P2*a0*b1^2*n0*n2 - 2*P2*a0*b1*b2*n0*n1 + 2*P2*a1^2*b0*n0*n2 - 2*P2*a1^2*b2*n0^2 - 2*P2*a1*a2*b0*n0*n1 + 2*P2*a1*a2*b1*n0^2 + 2*P2*a1*b0^2*n1*n2 - 2*P2*a1*b0*b1*n0*n2 - 2*P2*a1*b0*b2*n0*n1 + 2*P2*a1*b1*b2*n0^2 - 2*P2*a2*b0^2*n1^2 + 4*P2*a2*b0*b1*n0*n1 - 2*P2*a2*b1^2*n0^2 + a0^2*b1^2*n2^2 - 2*a0^2*b1*b2*n1*n2 + a0^2*b2^2*n1^2 - 2*a0*a1*b0*b1*n2^2 + 2*a0*a1*b0*b2*n1*n2 + 2*a0*a1*b1*b2*n0*n2 - 2*a0*a1*b2^2*n0*n1 + 2*a0*a2*b0*b1*n1*n2 - 2*a0*a2*b0*b2*n1^2 - 2*a0*a2*b1^2*n0*n2 + 2*a0*a2*b1*b2*n0*n1 + a1^2*b0^2*n2^2 - 2*a1^2*b0*b2*n0*n2 + a1^2*b2^2*n0^2 - 2*a1*a2*b0^2*n1*n2 + 2*a1*a2*b0*b1*n0*n2 + 2*a1*a2*b0*b2*n0*n1 - 2*a1*a2*b1*b2*n0^2 + a2^2*b0^2*n1^2 - 2*a2^2*b0*b1*n0*n1 + a2^2*b1^2*n0^2) * hn
  have hLag : ((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))^2 + (-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2))^2 + ((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2))^2 = (-4*P0*a0 - 4*P1*a1 - 4*P2*a2 + 4)*(-P0*b0 - P1*b1 - P2*b2 + 1) - (-P0*a0 - P0*b0 - P1*a1 - P1*b1 - P2*a2 - P2*b2 + a0*b0 + a1*b1 + a2*b2 + 1)^2 := by linear_combination (a0^2 - 2*a0*b0 + a1^2 - 2*a1*b1 + a2^2 - 2*a2*b2 + b0^2 + b1^2 + b2^2) * hP + (-2*P0*b0 - 2*P1*b1 - 2*P2*b2 + b0^2 + b1^2 + b2^2 + 1) * ha + (-2*P0*a0 - 2*P1*a1 - 2*P2*a2 + 2) * hb
  have hGram : (P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0)) ^ 2 = -(P0*a0 + P1*a1 + P2*a2)^2 + (2*P0*a0 + 2*P1*a1 + 2*P2*a2)*(P0*b0 + P1*b1 + P2*b2)*(a0*b0 + a1*b1 + a2*b2) - (P0*b0 + P1*b1 + P2*b2)^2 - (a0*b0 + a1*b1 + a2*b2)^2 + 1 := by linear_combination (-2*a0^2*b0^2 + a0^2 - 2*a0*a1*b0*b1 - 2*a0*a2*b0*b2 + a1^2*b2^2 - 2*a1*a2*b1*b2 + a2^2*b1^2 + b0^2) * hP + (-2*P0*P1*b0*b1 - 2*P0*P2*b0*b2 + 2*P1^2*b0^2 + P1^2*b2^2 - P1^2 - 2*P1*P2*b1*b2 + 2*P2^2*b0^2 + P2^2*b1^2 - P2^2 - b0^2 + 1) * ha + (-2*P0*P1*a0*a1 - 2*P0*P2*a0*a2 - 2*P1^2*a1^2 - P1^2*a2^2 + P1^2 - 2*P1*P2*a1*a2 - P2^2*a1^2 - 2*P2^2*a2^2 + P2^2 + a1^2 + a2^2) * hb
  have hk : n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1)) = 0 := by
    have h0 : (n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) * (P0*n0 + P1*n1 + P2*n2) = 0 := by linear_combination -hDk + hD
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · linarith
  have key : 2 * (1 - (P0*a0 + P1*a1 + P2*a2)) * (1 - (P0*b0 + P1*b1 + P2*b2)) * (1 - (a0*b0 + a1*b1 + a2*b2)) = 0 := by
    linear_combination (-1) * hLag + (1) * hNN + (P0*a1*n2 - P0*a2*n1 - P0*b1*n2 + P0*b2*n1 - P1*a0*n2 + P1*a2*n0 + P1*b0*n2 - P1*b2*n0 + P2*a0*n1 - P2*a1*n0 - P2*b0*n1 + P2*b1*n0 + a0*b1*n2 - a0*b2*n1 - a1*b0*n2 + a1*b2*n0 + a2*b0*n1 - a2*b1*n0) * hk + (1) * hGram + (-P0*a1*b2 + P0*a2*b1 + P1*a0*b2 - P1*a2*b0 - P2*a0*b1 + P2*a1*b0) * hD
  have hA' : 0 < 1 - (P0*a0 + P1*a1 + P2*a2) := by linarith
  have hB' : 0 < 1 - (P0*b0 + P1*b1 + P2*b2) := by linarith
  have hC' : 0 < 1 - (a0*b0 + a1*b1 + a2*b2) := by linarith
  have : 0 < 2 * (1 - (P0*a0 + P1*a1 + P2*a2)) * (1 - (P0*b0 + P1*b1 + P2*b2)) * (1 - (a0*b0 + a1*b1 + a2*b2)) := by positivity
  linarith

theorem det3_ne_zero (P a b n : Fin 3 → ℝ) (hP : dot P P = 1) (ha : dot a a = 1)
    (hb : dot b b = 1) (hn : dot n n = 1) (hσ : 0 < dot n P) (hna : dot n a = dot n P)
    (hnb : dot n b = dot n P) (hu : dot P a < 1) (hv : dot P b < 1) (hw : dot a b < 1) :
    det3 P a b ≠ 0 := by
  simp only [dot, Fin.sum_univ_three] at hP ha hb hn hσ hna hnb hu hv hw
  exact det_ne_zero_scalar (P 0) (P 1) (P 2) (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (n 0) (n 1) (n 2)
    hP ha hb hn hσ hna hnb hu hv hw


/-- Height identity for a supporting plane: `Gram · (1 - σ²) = 2σ²(1-u)(1-v)(1-w)`. -/
theorem gram_height_scalar (P0 P1 P2 a0 a1 a2 b0 b1 b2 n0 n1 n2 : ℝ)
    (hP : P0 * P0 + P1 * P1 + P2 * P2 = 1) (ha : a0 * a0 + a1 * a1 + a2 * a2 = 1) (hb : b0 * b0 + b1 * b1 + b2 * b2 = 1)
    (hn : n0 * n0 + n1 * n1 + n2 * n2 = 1)
    (hna : n0 * a0 + n1 * a1 + n2 * a2 = n0 * P0 + n1 * P1 + n2 * P2) (hnb : n0 * b0 + n1 * b1 + n2 * b2 = n0 * P0 + n1 * P1 + n2 * P2) :
    ((1 - (P0 * a0 + P1 * a1 + P2 * a2) ^ 2) * (1 - (P0 * b0 + P1 * b1 + P2 * b2) ^ 2) - ((a0 * b0 + a1 * b1 + a2 * b2) - (P0 * a0 + P1 * a1 + P2 * a2) * (P0 * b0 + P1 * b1 + P2 * b2)) ^ 2) *
      (1 - (n0 * P0 + n1 * P1 + n2 * P2) ^ 2) =
      2 * (n0 * P0 + n1 * P1 + n2 * P2) ^ 2 * (1 - (P0 * a0 + P1 * a1 + P2 * a2)) * (1 - (P0 * b0 + P1 * b1 + P2 * b2)) * (1 - (a0 * b0 + a1 * b1 + a2 * b2)) := by
  have hN0 : (-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2) = n0*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (-P1*a2 + P1*b2 + P2*a1 - P2*b1 - a1*b2 + a2*b1) * hn + (P1*n2 - P2*n1 - b1*n2 + b2*n1) * hna + (-P1*n2 + P2*n1 + a1*n2 - a2*n1) * hnb
  have hN1 : -(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2) = n1*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (P0*a2 - P0*b2 - P2*a0 + P2*b0 + a0*b2 - a2*b0) * hn + (-P0*n2 + P2*n0 + b0*n2 - b2*n0) * hna + (P0*n2 - P2*n0 - a0*n2 + a2*n0) * hnb
  have hN2 : (-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1) = n2*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (-P0*a1 + P0*b1 + P1*a0 - P1*b0 - a0*b1 + a1*b0) * hn + (P0*n1 - P1*n0 - b0*n1 + b1*n0) * hna + (-P0*n1 + P1*n0 + a0*n1 - a1*n0) * hnb
  have hDk : P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0) = (P0*n0 + P1*n1 + P2*n2)*(n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))) := by linear_combination (P0) * hN0 + (P1) * hN1 + (P2) * hN2
  have hNN : ((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))^2 + (-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2))^2 + ((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2))^2 = (n0*((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2)) + n1*(-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2)) + n2*((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1)))^2 := by linear_combination (P0*a1*n0*n2 - P0*a2*n0*n1 - P0*b1*n0*n2 + P0*b2*n0*n1 - P1*a0*n0*n2 + P1*a2*n0^2 + P1*a2 + P1*b0*n0*n2 - P1*b2*n0^2 - P1*b2 + P2*a0*n0*n1 - P2*a1*n0^2 - P2*a1 - P2*b0*n0*n1 + P2*b1*n0^2 + P2*b1 + a0*b1*n0*n2 - a0*b2*n0*n1 - a1*b0*n0*n2 + a1*b2*n0^2 + a1*b2 + a2*b0*n0*n1 - a2*b1*n0^2 - a2*b1) * hN0 + (P0*a1*n1*n2 - P0*a2*n1^2 - P0*a2 - P0*b1*n1*n2 + P0*b2*n1^2 + P0*b2 - P1*a0*n1*n2 + P1*a2*n0*n1 + P1*b0*n1*n2 - P1*b2*n0*n1 + P2*a0*n1^2 + P2*a0 - P2*a1*n0*n1 - P2*b0*n1^2 - P2*b0 + P2*b1*n0*n1 + a0*b1*n1*n2 - a0*b2*n1^2 - a0*b2 - a1*b0*n1*n2 + a1*b2*n0*n1 + a2*b0*n1^2 + a2*b0 - a2*b1*n0*n1) * hN1 + (P0*a1*n2^2 + P0*a1 - P0*a2*n1*n2 - P0*b1*n2^2 - P0*b1 + P0*b2*n1*n2 - P1*a0*n2^2 - P1*a0 + P1*a2*n0*n2 + P1*b0*n2^2 + P1*b0 - P1*b2*n0*n2 + P2*a0*n1*n2 - P2*a1*n0*n2 - P2*b0*n1*n2 + P2*b1*n0*n2 + a0*b1*n2^2 + a0*b1 - a0*b2*n1*n2 - a1*b0*n2^2 - a1*b0 + a1*b2*n0*n2 + a2*b0*n1*n2 - a2*b1*n0*n2) * hN2 + (P0^2*a1^2*n2^2 - 2*P0^2*a1*a2*n1*n2 - 2*P0^2*a1*b1*n2^2 + 2*P0^2*a1*b2*n1*n2 + P0^2*a2^2*n1^2 + 2*P0^2*a2*b1*n1*n2 - 2*P0^2*a2*b2*n1^2 + P0^2*b1^2*n2^2 - 2*P0^2*b1*b2*n1*n2 + P0^2*b2^2*n1^2 - 2*P0*P1*a0*a1*n2^2 + 2*P0*P1*a0*a2*n1*n2 + 2*P0*P1*a0*b1*n2^2 - 2*P0*P1*a0*b2*n1*n2 + 2*P0*P1*a1*a2*n0*n2 + 2*P0*P1*a1*b0*n2^2 - 2*P0*P1*a1*b2*n0*n2 - 2*P0*P1*a2^2*n0*n1 - 2*P0*P1*a2*b0*n1*n2 - 2*P0*P1*a2*b1*n0*n2 + 4*P0*P1*a2*b2*n0*n1 - 2*P0*P1*b0*b1*n2^2 + 2*P0*P1*b0*b2*n1*n2 + 2*P0*P1*b1*b2*n0*n2 - 2*P0*P1*b2^2*n0*n1 + 2*P0*P2*a0*a1*n1*n2 - 2*P0*P2*a0*a2*n1^2 - 2*P0*P2*a0*b1*n1*n2 + 2*P0*P2*a0*b2*n1^2 - 2*P0*P2*a1^2*n0*n2 + 2*P0*P2*a1*a2*n0*n1 - 2*P0*P2*a1*b0*n1*n2 + 4*P0*P2*a1*b1*n0*n2 - 2*P0*P2*a1*b2*n0*n1 + 2*P0*P2*a2*b0*n1^2 - 2*P0*P2*a2*b1*n0*n1 + 2*P0*P2*b0*b1*n1*n2 - 2*P0*P2*b0*b2*n1^2 - 2*P0*P2*b1^2*n0*n2 + 2*P0*P2*b1*b2*n0*n1 + 2*P0*a0*a1*b1*n2^2 - 2*P0*a0*a1*b2*n1*n2 - 2*P0*a0*a2*b1*n1*n2 + 2*P0*a0*a2*b2*n1^2 - 2*P0*a0*b1^2*n2^2 + 4*P0*a0*b1*b2*n1*n2 - 2*P0*a0*b2^2*n1^2 - 2*P0*a1^2*b0*n2^2 + 2*P0*a1^2*b2*n0*n2 + 4*P0*a1*a2*b0*n1*n2 - 2*P0*a1*a2*b1*n0*n2 - 2*P0*a1*a2*b2*n0*n1 + 2*P0*a1*b0*b1*n2^2 - 2*P0*a1*b0*b2*n1*n2 - 2*P0*a1*b1*b2*n0*n2 + 2*P0*a1*b2^2*n0*n1 - 2*P0*a2^2*b0*n1^2 + 2*P0*a2^2*b1*n0*n1 - 2*P0*a2*b0*b1*n1*n2 + 2*P0*a2*b0*b2*n1^2 + 2*P0*a2*b1^2*n0*n2 - 2*P0*a2*b1*b2*n0*n1 + P1^2*a0^2*n2^2 - 2*P1^2*a0*a2*n0*n2 - 2*P1^2*a0*b0*n2^2 + 2*P1^2*a0*b2*n0*n2 + P1^2*a2^2*n0^2 + 2*P1^2*a2*b0*n0*n2 - 2*P1^2*a2*b2*n0^2 + P1^2*b0^2*n2^2 - 2*P1^2*b0*b2*n0*n2 + P1^2*b2^2*n0^2 - 2*P1*P2*a0^2*n1*n2 + 2*P1*P2*a0*a1*n0*n2 + 2*P1*P2*a0*a2*n0*n1 + 4*P1*P2*a0*b0*n1*n2 - 2*P1*P2*a0*b1*n0*n2 - 2*P1*P2*a0*b2*n0*n1 - 2*P1*P2*a1*a2*n0^2 - 2*P1*P2*a1*b0*n0*n2 + 2*P1*P2*a1*b2*n0^2 - 2*P1*P2*a2*b0*n0*n1 + 2*P1*P2*a2*b1*n0^2 - 2*P1*P2*b0^2*n1*n2 + 2*P1*P2*b0*b1*n0*n2 + 2*P1*P2*b0*b2*n0*n1 - 2*P1*P2*b1*b2*n0^2 - 2*P1*a0^2*b1*n2^2 + 2*P1*a0^2*b2*n1*n2 + 2*P1*a0*a1*b0*n2^2 - 2*P1*a0*a1*b2*n0*n2 - 2*P1*a0*a2*b0*n1*n2 + 4*P1*a0*a2*b1*n0*n2 - 2*P1*a0*a2*b2*n0*n1 + 2*P1*a0*b0*b1*n2^2 - 2*P1*a0*b0*b2*n1*n2 - 2*P1*a0*b1*b2*n0*n2 + 2*P1*a0*b2^2*n0*n1 - 2*P1*a1*a2*b0*n0*n2 + 2*P1*a1*a2*b2*n0^2 - 2*P1*a1*b0^2*n2^2 + 4*P1*a1*b0*b2*n0*n2 - 2*P1*a1*b2^2*n0^2 + 2*P1*a2^2*b0*n0*n1 - 2*P1*a2^2*b1*n0^2 + 2*P1*a2*b0^2*n1*n2 - 2*P1*a2*b0*b1*n0*n2 - 2*P1*a2*b0*b2*n0*n1 + 2*P1*a2*b1*b2*n0^2 + P2^2*a0^2*n1^2 - 2*P2^2*a0*a1*n0*n1 - 2*P2^2*a0*b0*n1^2 + 2*P2^2*a0*b1*n0*n1 + P2^2*a1^2*n0^2 + 2*P2^2*a1*b0*n0*n1 - 2*P2^2*a1*b1*n0^2 + P2^2*b0^2*n1^2 - 2*P2^2*b0*b1*n0*n1 + P2^2*b1^2*n0^2 + 2*P2*a0^2*b1*n1*n2 - 2*P2*a0^2*b2*n1^2 - 2*P2*a0*a1*b0*n1*n2 - 2*P2*a0*a1*b1*n0*n2 + 4*P2*a0*a1*b2*n0*n1 + 2*P2*a0*a2*b0*n1^2 - 2*P2*a0*a2*b1*n0*n1 - 2*P2*a0*b0*b1*n1*n2 + 2*P2*a0*b0*b2*n1^2 + 2*P2*a0*b1^2*n0*n2 - 2*P2*a0*b1*b2*n0*n1 + 2*P2*a1^2*b0*n0*n2 - 2*P2*a1^2*b2*n0^2 - 2*P2*a1*a2*b0*n0*n1 + 2*P2*a1*a2*b1*n0^2 + 2*P2*a1*b0^2*n1*n2 - 2*P2*a1*b0*b1*n0*n2 - 2*P2*a1*b0*b2*n0*n1 + 2*P2*a1*b1*b2*n0^2 - 2*P2*a2*b0^2*n1^2 + 4*P2*a2*b0*b1*n0*n1 - 2*P2*a2*b1^2*n0^2 + a0^2*b1^2*n2^2 - 2*a0^2*b1*b2*n1*n2 + a0^2*b2^2*n1^2 - 2*a0*a1*b0*b1*n2^2 + 2*a0*a1*b0*b2*n1*n2 + 2*a0*a1*b1*b2*n0*n2 - 2*a0*a1*b2^2*n0*n1 + 2*a0*a2*b0*b1*n1*n2 - 2*a0*a2*b0*b2*n1^2 - 2*a0*a2*b1^2*n0*n2 + 2*a0*a2*b1*b2*n0*n1 + a1^2*b0^2*n2^2 - 2*a1^2*b0*b2*n0*n2 + a1^2*b2^2*n0^2 - 2*a1*a2*b0^2*n1*n2 + 2*a1*a2*b0*b1*n0*n2 + 2*a1*a2*b0*b2*n0*n1 - 2*a1*a2*b1*b2*n0^2 + a2^2*b0^2*n1^2 - 2*a2^2*b0*b1*n0*n1 + a2^2*b1^2*n0^2) * hn
  have hLag : ((-P0 + a0)*(-P1 + b1) - (-P0 + b0)*(-P1 + a1))^2 + (-(-P0 + a0)*(-P2 + b2) + (-P0 + b0)*(-P2 + a2))^2 + ((-P1 + a1)*(-P2 + b2) - (-P1 + b1)*(-P2 + a2))^2 = (-4*P0*a0 - 4*P1*a1 - 4*P2*a2 + 4)*(-P0*b0 - P1*b1 - P2*b2 + 1) - (-P0*a0 - P0*b0 - P1*a1 - P1*b1 - P2*a2 - P2*b2 + a0*b0 + a1*b1 + a2*b2 + 1)^2 := by linear_combination (a0^2 - 2*a0*b0 + a1^2 - 2*a1*b1 + a2^2 - 2*a2*b2 + b0^2 + b1^2 + b2^2) * hP + (-2*P0*b0 - 2*P1*b1 - 2*P2*b2 + b0^2 + b1^2 + b2^2 + 1) * ha + (-2*P0*a0 - 2*P1*a1 - 2*P2*a2 + 2) * hb
  have hGram : (P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0)) ^ 2 = -(P0*a0 + P1*a1 + P2*a2)^2 + (2*P0*a0 + 2*P1*a1 + 2*P2*a2)*(P0*b0 + P1*b1 + P2*b2)*(a0*b0 + a1*b1 + a2*b2) - (P0*b0 + P1*b1 + P2*b2)^2 - (a0*b0 + a1*b1 + a2*b2)^2 + 1 := by linear_combination (-2*a0^2*b0^2 + a0^2 - 2*a0*a1*b0*b1 - 2*a0*a2*b0*b2 + a1^2*b2^2 - 2*a1*a2*b1*b2 + a2^2*b1^2 + b0^2) * hP + (-2*P0*P1*b0*b1 - 2*P0*P2*b0*b2 + 2*P1^2*b0^2 + P1^2*b2^2 - P1^2 - 2*P1*P2*b1*b2 + 2*P2^2*b0^2 + P2^2*b1^2 - P2^2 - b0^2 + 1) * ha + (-2*P0*P1*a0*a1 - 2*P0*P2*a0*a2 - 2*P1^2*a1^2 - P1^2*a2^2 + P1^2 - 2*P1*P2*a1*a2 - P2^2*a1^2 - 2*P2^2*a2^2 + P2^2 + a1^2 + a2^2) * hb
  linear_combination (-1) * hGram + (P0^2*a1*n0*n2 - P0^2*a2*n0*n1 - P0^2*b1*n0*n2 + P0^2*b2*n0*n1 - P0*P1*a0*n0*n2 + P0*P1*a1*n1*n2 + P0*P1*a2*n0^2 - P0*P1*a2*n1^2 + P0*P1*b0*n0*n2 - P0*P1*b1*n1*n2 - P0*P1*b2*n0^2 + P0*P1*b2*n1^2 + P0*P2*a0*n0*n1 - P0*P2*a1*n0^2 + P0*P2*a1*n2^2 - P0*P2*a2*n1*n2 - P0*P2*b0*n0*n1 + P0*P2*b1*n0^2 - P0*P2*b1*n2^2 + P0*P2*b2*n1*n2 + P0*a0*b1*n0*n2 - P0*a0*b2*n0*n1 - P0*a1*b0*n0*n2 + P0*a1*b2*n0^2 + P0*a1*b2 + P0*a2*b0*n0*n1 - P0*a2*b1*n0^2 - P0*a2*b1 - P1^2*a0*n1*n2 + P1^2*a2*n0*n1 + P1^2*b0*n1*n2 - P1^2*b2*n0*n1 + P1*P2*a0*n1^2 - P1*P2*a0*n2^2 - P1*P2*a1*n0*n1 + P1*P2*a2*n0*n2 - P1*P2*b0*n1^2 + P1*P2*b0*n2^2 + P1*P2*b1*n0*n1 - P1*P2*b2*n0*n2 + P1*a0*b1*n1*n2 - P1*a0*b2*n1^2 - P1*a0*b2 - P1*a1*b0*n1*n2 + P1*a1*b2*n0*n1 + P1*a2*b0*n1^2 + P1*a2*b0 - P1*a2*b1*n0*n1 + P2^2*a0*n1*n2 - P2^2*a1*n0*n2 - P2^2*b0*n1*n2 + P2^2*b1*n0*n2 + P2*a0*b1*n2^2 + P2*a0*b1 - P2*a0*b2*n1*n2 - P2*a1*b0*n2^2 - P2*a1*b0 + P2*a1*b2*n0*n2 + P2*a2*b0*n1*n2 - P2*a2*b1*n0*n2) * hDk + (-P0^2*n0^2 - 2*P0*P1*n0*n1 - 2*P0*P2*n0*n2 - P1^2*n1^2 - 2*P1*P2*n1*n2 - P2^2*n2^2) * hNN + (P0^2*n0^2 + 2*P0*P1*n0*n1 + 2*P0*P2*n0*n2 + P1^2*n1^2 + 2*P1*P2*n1*n2 + P2^2*n2^2) * hLag

theorem gram_nonneg_scalar (P0 P1 P2 a0 a1 a2 b0 b1 b2 : ℝ)
    (hP : P0 * P0 + P1 * P1 + P2 * P2 = 1) (ha : a0 * a0 + a1 * a1 + a2 * a2 = 1) (hb : b0 * b0 + b1 * b1 + b2 * b2 = 1) :
    0 ≤ (1 - (P0 * a0 + P1 * a1 + P2 * a2) ^ 2) * (1 - (P0 * b0 + P1 * b1 + P2 * b2) ^ 2) - ((a0 * b0 + a1 * b1 + a2 * b2) - (P0 * a0 + P1 * a1 + P2 * a2) * (P0 * b0 + P1 * b1 + P2 * b2)) ^ 2 := by
  have hGram : (P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0)) ^ 2 = -(P0*a0 + P1*a1 + P2*a2)^2 + (2*P0*a0 + 2*P1*a1 + 2*P2*a2)*(P0*b0 + P1*b1 + P2*b2)*(a0*b0 + a1*b1 + a2*b2) - (P0*b0 + P1*b1 + P2*b2)^2 - (a0*b0 + a1*b1 + a2*b2)^2 + 1 := by linear_combination (-2*a0^2*b0^2 + a0^2 - 2*a0*a1*b0*b1 - 2*a0*a2*b0*b2 + a1^2*b2^2 - 2*a1*a2*b1*b2 + a2^2*b1^2 + b0^2) * hP + (-2*P0*P1*b0*b1 - 2*P0*P2*b0*b2 + 2*P1^2*b0^2 + P1^2*b2^2 - P1^2 - 2*P1*P2*b1*b2 + 2*P2^2*b0^2 + P2^2*b1^2 - P2^2 - b0^2 + 1) * ha + (-2*P0*P1*a0*a1 - 2*P0*P2*a0*a2 - 2*P1^2*a1^2 - P1^2*a2^2 + P1^2 - 2*P1*P2*a1*a2 - P2^2*a1^2 - 2*P2^2*a2^2 + P2^2 + a1^2 + a2^2) * hb
  have e : (1 - (P0 * a0 + P1 * a1 + P2 * a2) ^ 2) * (1 - (P0 * b0 + P1 * b1 + P2 * b2) ^ 2) - ((a0 * b0 + a1 * b1 + a2 * b2) - (P0 * a0 + P1 * a1 + P2 * a2) * (P0 * b0 + P1 * b1 + P2 * b2)) ^ 2 = (P0*(a1*b2 - a2*b1) + P1*(-a0*b2 + a2*b0) + P2*(a0*b1 - a1*b0)) ^ 2 := by
    linear_combination (-1) * hGram
  rw [e]; exact sq_nonneg _

theorem gram_height (P a b n : Fin 3 → ℝ) (hP : dot P P = 1) (ha : dot a a = 1)
    (hb : dot b b = 1) (hn : dot n n = 1) (hna : dot n a = dot n P) (hnb : dot n b = dot n P) :
    ((1 - dot P a ^ 2) * (1 - dot P b ^ 2) - (dot a b - dot P a * dot P b) ^ 2) * (1 - dot n P ^ 2) =
      2 * dot n P ^ 2 * (1 - dot P a) * (1 - dot P b) * (1 - dot a b) := by
  simp only [dot, Fin.sum_univ_three] at hP ha hb hn hna hnb ⊢
  exact gram_height_scalar (P 0) (P 1) (P 2) (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) (n 0) (n 1) (n 2)
    hP ha hb hn hna hnb

theorem gram_nonneg (P a b : Fin 3 → ℝ) (hP : dot P P = 1) (ha : dot a a = 1) (hb : dot b b = 1) :
    0 ≤ (1 - dot P a ^ 2) * (1 - dot P b ^ 2) - (dot a b - dot P a * dot P b) ^ 2 := by
  simp only [dot, Fin.sum_univ_three] at hP ha hb ⊢
  exact gram_nonneg_scalar (P 0) (P 1) (P 2) (a 0) (a 1) (a 2) (b 0) (b 1) (b 2) hP ha hb

end Thomson.Frame3D



/-!
# No site of a supporting-plane mesh is adjacent to all ten others (covering radius < 60°)

Claude, 2026-12-10. Standalone core of the degree-10 exclusion used by the external `degree` premise.
Argument (`degree7_only/HIGH_DEGREES.json`, `degree10`): every face lies on a supporting plane of unit
normal `n` and height `s`; the covering radius gives `cos r ≤ s`, and two sites on that plane satisfy
`2 s² - 1 ≤ pᵢ·pⱼ` because `2 (pᵢ·pⱼ - (2 s² - 1)) = ‖pᵢ + pⱼ - 2 s n‖²`. The site covering `-pᵢ` has
`pᵢ·pₖ ≤ -cos r`. If it is a neighbour of `i`, then `2 c² + c - 1 ≤ 0` with `c = cos r > 1/2`, impossible.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace Thomson.DegreeHigh

/-- Two unit sites on a common plane `n · x = s` (`n` a unit vector) have `p i · p j ≥ 2 s² - 1`. -/
theorem plane_pair_dot {p : Configuration 11} (hs : OnUnitSphere p) {n : Fin 3 → ℝ}
    (hn : dot n n = 1) {i j : Fin 11} {s : ℝ} (hi : dot n (p i) = s) (hj : dot n (p j) = s) :
    2 * s ^ 2 - 1 ≤ dot (p i) (p j) := by
  have hsi := hs i
  have hsj := hs j
  have key : dot (p i) (p j) - (2 * s ^ 2 - 1) =
      ((p i 0 + p j 0 - 2 * s * n 0) ^ 2 + (p i 1 + p j 1 - 2 * s * n 1) ^ 2 +
        (p i 2 + p j 2 - 2 * s * n 2) ^ 2) / 2 := by
    simp only [dot, Fin.sum_univ_three] at hn hi hj ⊢
    simp only [Fin.sum_univ_three] at hsi hsj
    linear_combination (-1 / 2 : ℝ) * hsi + (-1 / 2 : ℝ) * hsj + (-2 * s ^ 2) * hn +
      (2 * s) * hi + (2 * s) * hj
  have hnn : 0 ≤ ((p i 0 + p j 0 - 2 * s * n 0) ^ 2 + (p i 1 + p j 1 - 2 * s * n 1) ^ 2 +
        (p i 2 + p j 2 - 2 * s * n 2) ^ 2) / 2 := by positivity
  linarith

/-- The height of a supporting plane is at least the cosine of the covering radius. -/
theorem height_ge {p : Configuration 11} {r : ℝ} (hr : CoveringRadius.HasRadius p r)
    {n : Fin 3 → ℝ} (hn : dot n n = 1) {s : ℝ} (hup : ∀ k, dot n (p k) ≤ s) :
    Real.cos (r * Real.pi / 180) ≤ s := by
  obtain ⟨k, hk⟩ := hr.2.2.1 n hn
  exact hk.trans (hup k)

/-- `cos r° > 1/2` for `0 ≤ r < 60`. -/
theorem half_lt_cos {r : ℝ} (h0 : 0 ≤ r) (h60 : r < 60) :
    (1 / 2 : ℝ) < Real.cos (r * Real.pi / 180) := by
  have hp := Real.pi_pos
  rw [← Real.cos_pi_div_three]
  apply Real.cos_lt_cos_of_nonneg_of_le_pi
  · exact div_nonneg (mul_nonneg h0 hp.le) (by norm_num)
  · linarith
  · nlinarith [mul_pos (sub_pos.mpr h60) hp]

/-- Core degree-10 exclusion: with every face on a supporting plane and covering radius `r < 60`,
no site `i` shares a face with every other site. -/
theorem no_full_star {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List (Fin 11 × Fin 11 × Fin 11)}
    (sup : ∀ f ∈ fs, ∃ n : Fin 3 → ℝ, dot n n = 1 ∧ 0 < dot n (p f.1) ∧
      dot n (p f.2.1) = dot n (p f.1) ∧ dot n (p f.2.2) = dot n (p f.1) ∧
      ∀ k, dot n (p k) ≤ dot n (p f.1))
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (h60 : r < 60) (i : Fin 11)
    (star : ∀ k, k ≠ i → ∃ f ∈ fs, (f.1 = i ∨ f.2.1 = i ∨ f.2.2 = i) ∧
      (f.1 = k ∨ f.2.1 = k ∨ f.2.2 = k)) : False := by
  have hhalf := half_lt_cos hr.1 h60
  have hy : dot (-(p i)) (-(p i)) = 1 := by
    have := hs i
    simp only [dot, Fin.sum_univ_three, Pi.neg_apply] at this ⊢
    linear_combination this
  obtain ⟨k, hk⟩ := hr.2.2.1 (-(p i)) hy
  have hneg : dot (-(p i)) (p k) = - dot (p i) (p k) := by
    simp only [dot, Fin.sum_univ_three, Pi.neg_apply]
    ring
  have hk' : dot (p i) (p k) ≤ - Real.cos (r * Real.pi / 180) := by linarith
  have hki : k ≠ i := by
    rintro rfl
    have h1 : dot (p k) (p k) = 1 := by
      have := hs k
      simp only [dot, Fin.sum_univ_three] at this ⊢
      linear_combination this
    linarith
  obtain ⟨f, hf, hfi, hfk⟩ := star k hki
  obtain ⟨n, hn, _, h2, h3, hup⟩ := sup f hf
  have hcs := height_ge hr hn hup
  have hti : dot n (p i) = dot n (p f.1) := by
    rcases hfi with h | h | h
    · rw [← h]
    · rw [← h, h2]
    · rw [← h, h3]
  have htk : dot n (p k) = dot n (p f.1) := by
    rcases hfk with h | h | h
    · rw [← h]
    · rw [← h, h2]
    · rw [← h, h3]
  have hpair := plane_pair_dot hs hn hti htk
  have hc0 : 0 ≤ Real.cos (r * Real.pi / 180) := by linarith
  have hsq : Real.cos (r * Real.pi / 180) ^ 2 ≤ dot n (p f.1) ^ 2 := pow_le_pow_left₀ hc0 hcs 2
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 2 * Real.cos (r * Real.pi / 180) - 1)
    (by linarith : (0 : ℝ) < Real.cos (r * Real.pi / 180) + 1)]

/-! ## Link-degree form

`hasVertex` and `neighbors` below are verbatim copies of
`Thomson.DelaunayHandoff.CatalogDegreeTable.hasVertex/neighbors` (that module is not yet built here);
the bridge to the original names is by definitional unfolding once it is available. -/

def hasVertex (f : Fin 11 × Fin 11 × Fin 11) (i : Fin 11) : Bool := f.1 == i || f.2.1 == i || f.2.2 == i
def neighbors (fs : List (Fin 11 × Fin 11 × Fin 11)) (i : Fin 11) : Finset (Fin 11) :=
  Finset.univ.filter (fun j => i != j && fs.any (fun f => hasVertex f i && hasVertex f j))

theorem neighbors_subset (fs : List (Fin 11 × Fin 11 × Fin 11)) (i : Fin 11) :
    neighbors fs i ⊆ Finset.univ.erase i := by
  intro j hj
  simp only [neighbors, Finset.mem_filter, Bool.and_eq_true, bne_iff_ne] at hj
  exact Finset.mem_erase.mpr ⟨fun h => hj.2.1 h.symm, Finset.mem_univ _⟩

theorem card_erase_univ (i : Fin 11) : (Finset.univ.erase i).card = 10 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem neighbors_card_le_ten (fs : List (Fin 11 × Fin 11 × Fin 11)) (i : Fin 11) :
    (neighbors fs i).card ≤ 10 :=
  (card_erase_univ i) ▸ Finset.card_le_card (neighbors_subset fs i)

theorem star_of_card_ten {fs : List (Fin 11 × Fin 11 × Fin 11)} {i : Fin 11}
    (h : (neighbors fs i).card = 10) (k : Fin 11) (hk : k ≠ i) :
    ∃ f ∈ fs, (f.1 = i ∨ f.2.1 = i ∨ f.2.2 = i) ∧ (f.1 = k ∨ f.2.1 = k ∨ f.2.2 = k) := by
  have heq : neighbors fs i = Finset.univ.erase i :=
    Finset.eq_of_subset_of_card_le (neighbors_subset fs i) (by rw [card_erase_univ, h])
  have hmem : k ∈ neighbors fs i := by
    rw [heq]; exact Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
  simp only [neighbors, Finset.mem_filter, Bool.and_eq_true, List.any_eq_true, hasVertex,
    Bool.or_eq_true, beq_iff_eq] at hmem
  obtain ⟨_, _, f, hf, hfi, hfk⟩ := hmem
  exact ⟨f, hf, by tauto, by tauto⟩

/-- Degree-10 exclusion in the premise's form, for covering radius below 60°. -/
theorem degree_ne_ten {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List (Fin 11 × Fin 11 × Fin 11)}
    (sup : ∀ f ∈ fs, ∃ n : Fin 3 → ℝ, dot n n = 1 ∧ 0 < dot n (p f.1) ∧
      dot n (p f.2.1) = dot n (p f.1) ∧ dot n (p f.2.2) = dot n (p f.1) ∧
      ∀ k, dot n (p k) ≤ dot n (p f.1))
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (h60 : r < 60) (i : Fin 11) :
    (neighbors fs i).card ≠ 10 :=
  fun h => no_full_star hs sup hr h60 i (star_of_card_ten h)

/-- With the released radius bound `r < 103/2`: every link has at most nine vertices. -/
theorem degree_le_nine {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List (Fin 11 × Fin 11 × Fin 11)}
    (sup : ∀ f ∈ fs, ∃ n : Fin 3 → ℝ, dot n n = 1 ∧ 0 < dot n (p f.1) ∧
      dot n (p f.2.1) = dot n (p f.1) ∧ dot n (p f.2.2) = dot n (p f.1) ∧
      ∀ k, dot n (p k) ≤ dot n (p f.1))
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103 / 2) (i : Fin 11) :
    (neighbors fs i).card ≤ 9 := by
  have h1 := neighbors_card_le_ten fs i
  have h2 := degree_ne_ten hs sup hr (by linarith) i
  omega

end Thomson.DegreeHigh


/-! ## Bridge to the released names (`ThreePhysicalGraphs.support`, `CatalogDegreeTable.neighbors`)
Generated from `Degree10Core.lean` with the two imports below added; the core text is unchanged. -/

namespace Thomson.DegreeHigh
open Thomson.DelaunayHandoff

theorem neighbors_eq_catalog (fs : List ThreePhysicalGraphs.Face) (i : Fin 11) :
    neighbors fs i = CatalogDegreeTable.neighbors fs i := rfl

theorem degree_ne_ten_catalog {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (sup : ∀ f ∈ fs, ThreePhysicalGraphs.support p f)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (h60 : r < 60) (i : Fin 11) :
    (CatalogDegreeTable.neighbors fs i).card ≠ 10 :=
  degree_ne_ten hs sup hr h60 i

theorem degree_le_nine_catalog {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (sup : ∀ f ∈ fs, ThreePhysicalGraphs.support p f)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103 / 2) (i : Fin 11) :
    (CatalogDegreeTable.neighbors fs i).card ≤ 9 :=
  degree_le_nine hs sup hr hR i

end Thomson.DegreeHigh


/-! ## Form taking the released `BoundaryMesh` -/

namespace Thomson.DegreeHigh
open Thomson.DelaunayHandoff

theorem degree_le_nine_mesh {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (hm : BoundaryRegistration.BoundaryMesh p fs)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103 / 2) (i : Fin 11) :
    (CatalogDegreeTable.neighbors fs i).card ≤ 9 :=
  degree_le_nine_catalog hs hm.supports hr hR i

end Thomson.DegreeHigh



/-! ## Faces at a site: sectors in the tangent plane do not overlap; their angles sum to at most `2π` -/

namespace Thomson.Sectors
open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable
open Thomson.Frame3D Thomson.AngleArc Set Real

theorem unit_dot {p : Configuration 11} (hs : OnUnitSphere p) (i : Fin 11) :
    dot (p i) (p i) = 1 := by
  have := hs i
  simp only [dot, Fin.sum_univ_three] at this ⊢
  linear_combination this

theorem dot_comm' (x y : Fin 3 → ℝ) : dot x y = dot y x := by
  simp only [dot, Fin.sum_univ_three]; ring

/-- `g` lists `i, a, b` in cyclic order. -/
def Rot (g : Face) (i a b : Fin 11) : Prop := g = (i, a, b) ∨ g = (b, i, a) ∨ g = (a, b, i)

/-- The two corners of `g` other than `i`, in cyclic order. -/
def others (g : Face) (i : Fin 11) : Fin 11 × Fin 11 :=
  if g.1 = i then (g.2.1, g.2.2) else if g.2.1 = i then (g.2.2, g.1) else (g.1, g.2.1)

theorem rot_others (g : Face) (i : Fin 11) (h : g.1 = i ∨ g.2.1 = i ∨ g.2.2 = i) :
    Rot g i (others g i).1 (others g i).2 := by
  obtain ⟨x, y, z⟩ := g
  dsimp only at h
  unfold others Rot
  dsimp only
  split_ifs with h1 h2
  · left; rw [h1]
  · right; left; rw [h2]
  · right; right
    have h3 : z = i := by
      rcases h with h | h | h
      · exact absurd h h1
      · exact absurd h h2
      · exact h
    rw [h3]

theorem rot_distinct {g : Face} {i a b : Fin 11} (hr : Rot g i a b)
    (hc : g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2) : i ≠ a ∧ i ≠ b ∧ a ≠ b := by
  obtain ⟨h1, h2, h3⟩ := hc
  rcases hr with rfl | rfl | rfl
  · exact ⟨h1, h3, h2⟩
  · exact ⟨h2, Ne.symm h1, Ne.symm h3⟩
  · exact ⟨Ne.symm h3, Ne.symm h2, h1⟩

theorem support_rot {p : Configuration 11} {g : Face} {i a b : Fin 11} (hr : Rot g i a b)
    (hsup : support p g) : ∃ n : Fin 3 → ℝ, dot n n = 1 ∧ 0 < dot n (p i) ∧
      dot n (p a) = dot n (p i) ∧ dot n (p b) = dot n (p i) ∧ ∀ k, dot n (p k) ≤ dot n (p i) := by
  obtain ⟨n, hn, h0, h1, h2, hle⟩ := hsup
  rcases hr with rfl | rfl | rfl
  · exact ⟨n, hn, h0, h1, h2, hle⟩
  · dsimp only at h0 h1 h2 hle
    exact ⟨n, hn, by linarith, by linarith, by linarith, fun k => by linarith [hle k]⟩
  · dsimp only at h0 h1 h2 hle
    exact ⟨n, hn, by linarith, by linarith, by linarith, fun k => by linarith [hle k]⟩

theorem flat_rot {p : Configuration 11} {g : Face} {i a b : Fin 11} (hr : Rot g i a b)
    (z : Fin 3 → ℝ) (wi wa wb : ℝ) (hi : 0 < wi) (ha : 0 < wa) (hb : 0 < wb)
    (hsum : wi + wa + wb = 1) (hz : ∀ k, z k = wi * p i k + wa * p a k + wb * p b k) :
    flat p g z true := by
  rcases hr with rfl | rfl | rfl
  · exact ⟨wi, wa, wb, by simpa using And.intro hi (And.intro ha hb), hsum, hz⟩
  · exact ⟨wb, wi, wa, by simpa using And.intro hb (And.intro hi ha), by linarith,
      fun k => by dsimp only; rw [hz k]; ring⟩
  · exact ⟨wa, wb, wi, by simpa using And.intro ha (And.intro hb hi), by linarith,
      fun k => by dsimp only; rw [hz k]; ring⟩

/-- Tangent-plane coordinates at `p i`, frame built from `p A`. -/
noncomputable def Xc (p : Configuration 11) (i A x : Fin 11) : ℝ := dot (p x) (e1 (p i) (p A))
noncomputable def Yc (p : Configuration 11) (i A x : Fin 11) : ℝ := dot (p x) (e2 (p i) (p A))

/-- Two faces at `p i` whose open tangent cones share a point are the same face. -/
theorem cone_disjoint {p : Configuration 11} (hs : OnUnitSphere p) {fs : List Face}
    (hm : BoundaryMesh p fs) {i A : Fin 11} (hρ : 0 < 1 - dot (p i) (p A) ^ 2)
    {g h : Face} (hg : g ∈ fs) (hh : h ∈ fs) {a b a' b' : Fin 11}
    (hrg : Rot g i a b) (hrh : Rot h i a' b') {s t s' t' : ℝ}
    (hs0 : 0 < s) (ht0 : 0 < t) (hs0' : 0 < s') (ht0' : 0 < t')
    (hX : s * Xc p i A a + t * Xc p i A b = s' * Xc p i A a' + t' * Xc p i A b')
    (hY : s * Yc p i A a + t * Yc p i A b = s' * Yc p i A a' + t' * Yc p i A b') : g = h := by
  have hP : dot (p i) (p i) = 1 := unit_dot hs i
  have hA : dot (p A) (p A) = 1 := unit_dot hs A
  let v : Fin 3 → ℝ := fun k =>
    s * p a k + t * p b k - s' * p a' k - t' * p b' k - (s + t - s' - t') * p i k
  have lin : ∀ e : Fin 3 → ℝ, dot v e = s * dot (p a) e + t * dot (p b) e - s' * dot (p a') e -
      t' * dot (p b') e - (s + t - s' - t') * dot (p i) e := by
    intro e; simp only [v, dot, Fin.sum_univ_three]; ring
  have lin' : ∀ e : Fin 3 → ℝ, dot e v = s * dot e (p a) + t * dot e (p b) - s' * dot e (p a') -
      t' * dot e (p b') - (s + t - s' - t') * dot e (p i) := by
    intro e; simp only [v, dot, Fin.sum_univ_three]; ring
  have h1 : dot v (e1 (p i) (p A)) = 0 := by
    rw [lin, frame_e1_P (p i) (p A) hP]; simp only [Xc] at hX; linarith
  have h2 : dot v (e2 (p i) (p A)) = 0 := by
    rw [lin, frame_e2_P]; simp only [Yc] at hY; linarith
  have hv := eq_of_frame_zero (p i) (p A) v hP hA hρ h1 h2
  obtain ⟨ng, hng, hσg, hga, hgb, hgle⟩ := support_rot hrg (hm.supports g hg)
  obtain ⟨nh, hnh, hσh, hha, hhb, hhle⟩ := support_rot hrh (hm.supports h hh)
  have dotv : ∀ n : Fin 3 → ℝ, dot n v = dot v (p i) * dot n (p i) := by
    intro n
    have e : dot n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := by simp only [dot, Fin.sum_univ_three]
    rw [e, hv 0, hv 1, hv 2]; simp only [dot, Fin.sum_univ_three]; ring
  have hgv : 0 ≤ dot ng v := by
    rw [lin' ng, hga, hgb]
    nlinarith [mul_nonneg hs0'.le (sub_nonneg.mpr (hgle a')),
      mul_nonneg ht0'.le (sub_nonneg.mpr (hgle b'))]
  have hhv : dot nh v ≤ 0 := by
    rw [lin' nh, hha, hhb]
    nlinarith [mul_nonneg hs0.le (sub_nonneg.mpr (hhle a)),
      mul_nonneg ht0.le (sub_nonneg.mpr (hhle b))]
  rw [dotv] at hgv hhv
  have hμ1 : 0 ≤ dot v (p i) := by nlinarith
  have hμ2 : dot v (p i) ≤ 0 := by nlinarith
  have hμ : dot v (p i) = 0 := le_antisymm hμ2 hμ1
  have hv0 : ∀ k, v k = 0 := fun k => by rw [hv k, hμ, zero_mul]
  set lam := 1 / (1 + s + t + s' + t') with hlam
  have hden : 0 < 1 + s + t + s' + t' := by linarith
  have hlam0 : 0 < lam := by rw [hlam]; positivity
  have hlam1 : lam * (1 + s + t + s' + t') = 1 := by rw [hlam]; field_simp
  let z : Fin 3 → ℝ := fun k => (1 - lam * (s + t)) * p i k + lam * s * p a k + lam * t * p b k
  have fg : flat p g z true :=
    flat_rot hrg z (1 - lam * (s + t)) (lam * s) (lam * t)
      (by nlinarith [mul_pos hlam0 hs0', mul_pos hlam0 ht0'])
      (mul_pos hlam0 hs0) (mul_pos hlam0 ht0) (by ring) (fun k => rfl)
  have fh : flat p h z true :=
    flat_rot hrh z (1 - lam * (s' + t')) (lam * s') (lam * t')
      (by nlinarith [mul_pos hlam0 hs0, mul_pos hlam0 ht0])
      (mul_pos hlam0 hs0') (mul_pos hlam0 ht0') (by ring) (fun k => by
        have e := hv0 k
        simp only [v] at e
        simp only [z]
        linear_combination lam * e)
  exact hm.disjoint z g hg h hh fg fh

/-- Cosine of the tangent-plane angle at `p i` between the directions to `p a` and `p b`. -/
noncomputable def cosGap (p : Configuration 11) (i a b : Fin 11) : ℝ :=
  (dot (p a) (p b) - dot (p i) (p a) * dot (p i) (p b)) /
    (√(1 - dot (p i) (p a) ^ 2) * √(1 - dot (p i) (p b) ^ 2))

theorem cosGap_symm (p : Configuration 11) (i a b : Fin 11) : cosGap p i a b = cosGap p i b a := by
  unfold cosGap; rw [dot_comm' (p a) (p b)]; ring

theorem gap_eq {p : Configuration 11} (hs : OnUnitSphere p) (i A x y : Fin 11)
    (hρ : 0 < 1 - dot (p i) (p A) ^ 2) :
    gapAngle (Xc p i A x) (Yc p i A x) (Xc p i A y) (Yc p i A y) =
      Real.arccos (cosGap p i x y) := by
  have hP := unit_dot hs i
  have hA := unit_dot hs A
  have fxy := frame_dot (p i) (p A) (p x) (p y) hP hA
  have fxx := frame_dot (p i) (p A) (p x) (p x) hP hA
  have fyy := frame_dot (p i) (p A) (p y) (p y) hP hA
  rw [unit_dot hs x] at fxx
  rw [unit_dot hs y] at fyy
  have e1' : Xc p i A x * Xc p i A y + Yc p i A x * Yc p i A y =
      (1 - dot (p i) (p A) ^ 2) * (dot (p x) (p y) - dot (p i) (p x) * dot (p i) (p y)) := by
    simp only [Xc, Yc]; rw [fxy, dot_comm' (p x) (p i), dot_comm' (p y) (p i)]
  have e2' : Xc p i A x ^ 2 + Yc p i A x ^ 2 =
      (1 - dot (p i) (p A) ^ 2) * (1 - dot (p i) (p x) ^ 2) := by
    simp only [Xc, Yc]; rw [sq, sq, fxx, dot_comm' (p x) (p i)]; ring
  have e3' : Xc p i A y ^ 2 + Yc p i A y ^ 2 =
      (1 - dot (p i) (p A) ^ 2) * (1 - dot (p i) (p y) ^ 2) := by
    simp only [Xc, Yc]; rw [sq, sq, fyy, dot_comm' (p y) (p i)]; ring
  unfold gapAngle cosGap
  congr 1
  rw [e1', e2', e3', Real.sqrt_mul hρ.le, Real.sqrt_mul hρ.le]
  have hr : √(1 - dot (p i) (p A) ^ 2) * √(1 - dot (p i) (p A) ^ 2) = 1 - dot (p i) (p A) ^ 2 :=
    Real.mul_self_sqrt hρ.le
  rw [show √(1 - dot (p i) (p A) ^ 2) * √(1 - dot (p i) (p x) ^ 2) *
      (√(1 - dot (p i) (p A) ^ 2) * √(1 - dot (p i) (p y) ^ 2)) =
      (√(1 - dot (p i) (p A) ^ 2) * √(1 - dot (p i) (p A) ^ 2)) *
      (√(1 - dot (p i) (p x) ^ 2) * √(1 - dot (p i) (p y) ^ 2)) by ring, hr,
    mul_div_mul_left _ _ hρ.ne']

noncomputable def crossC (p : Configuration 11) (i A : Fin 11) (g : Face) : ℝ :=
  Xc p i A (others g i).1 * Yc p i A (others g i).2 - Yc p i A (others g i).1 * Xc p i A (others g i).2

noncomputable def orientC (p : Configuration 11) (i A : Fin 11) (g : Face) : ℝ × ℝ × ℝ × ℝ :=
  if 0 < crossC p i A g then
    (Xc p i A (others g i).1, Yc p i A (others g i).1, Xc p i A (others g i).2, Yc p i A (others g i).2)
  else
    (Xc p i A (others g i).2, Yc p i A (others g i).2, Xc p i A (others g i).1, Yc p i A (others g i).1)

def coneC (p : Configuration 11) (i A : Fin 11) (g : Face) : Set (ℝ × ℝ) :=
  {z | ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ z.1 = s * Xc p i A (others g i).1 + t * Xc p i A (others g i).2 ∧
    z.2 = s * Yc p i A (others g i).1 + t * Yc p i A (others g i).2}

theorem orient_pos (p : Configuration 11) (i A : Fin 11) (g : Face) (hc : crossC p i A g ≠ 0) :
    0 < (orientC p i A g).1 * (orientC p i A g).2.2.2 -
      (orientC p i A g).2.1 * (orientC p i A g).2.2.1 := by
  by_cases h : 0 < crossC p i A g
  · rw [orientC, if_pos h]; simpa [crossC] using h
  · rw [orientC, if_neg h]
    have h' : crossC p i A g < 0 := lt_of_le_of_ne (not_lt.mp h) hc
    simp only [crossC] at h'
    dsimp only
    linarith

theorem orient_arc (p : Configuration 11) (i A : Fin 11) (g : Face) (hc : crossC p i A g ≠ 0)
    (α₀ : ℝ) (t : ℝ)
    (ht : t ∈ Ioo (startAngle α₀ (orientC p i A g).1 (orientC p i A g).2.1)
      (startAngle α₀ (orientC p i A g).1 (orientC p i A g).2.1 +
        gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
          (orientC p i A g).2.2.2)) :
    (Real.cos t, Real.sin t) ∈ coneC p i A g := by
  obtain ⟨s, r, hs, hr, h1, h2⟩ := (vec_arc α₀ _ _ _ _ (orient_pos p i A g hc)).2.2.2 t ht
  by_cases h : 0 < crossC p i A g
  · rw [orientC, if_pos h] at h1 h2
    exact ⟨s, r, hs, hr, h1, h2⟩
  · rw [orientC, if_neg h] at h1 h2
    exact ⟨r, s, hr, hs, by dsimp only at h1 ⊢; linarith, by dsimp only at h2 ⊢; linarith⟩

theorem orient_gap {p : Configuration 11} (hs : OnUnitSphere p) (i A : Fin 11) (g : Face)
    (hρ : 0 < 1 - dot (p i) (p A) ^ 2) :
    gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
      (orientC p i A g).2.2.2 = Real.arccos (cosGap p i (others g i).1 (others g i).2) := by
  by_cases h : 0 < crossC p i A g
  · rw [orientC, if_pos h]; exact gap_eq hs i A _ _ hρ
  · rw [orientC, if_neg h, cosGap_symm]; exact gap_eq hs i A _ _ hρ

/-- **Angle sum at a site.** For a boundary mesh of eleven distinct unit sites, the tangent-plane
angles at `p i` of the faces containing `i` add up to at most `2π`. -/
theorem angle_sum_le {p : Configuration 11} (hs : OnUnitSphere p) {fs : List Face}
    (hm : BoundaryMesh p fs) (hlt : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) < 1)
    (hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2) (i : Fin 11) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      Real.arccos (cosGap p i (others g i).1 (others g i).2) ≤ 2 * π := by
  set T := (fs.filter (fun g => hasVertex g i)).toFinset with hT
  have memT : ∀ g ∈ T, g ∈ fs ∧ Rot g i (others g i).1 (others g i).2 := by
    intro g hg
    rw [hT, List.mem_toFinset, List.mem_filter] at hg
    refine ⟨hg.1, rot_others g i ?_⟩
    have h2 := hg.2
    simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at h2
    tauto
  rcases T.eq_empty_or_nonempty with hE | ⟨f₀, hf₀⟩
  · rw [hE, Finset.sum_empty]; exact Real.two_pi_pos.le
  obtain ⟨hf₀fs, hr₀⟩ := memT f₀ hf₀
  have hdist₀ := rot_distinct hr₀ (hcorner f₀ hf₀fs)
  obtain ⟨n₀, hn₀, hσ₀, ha₀, -, -⟩ := support_rot hr₀ (hm.supports f₀ hf₀fs)
  set A := (others f₀ i).1 with hAdef
  have hlow : -1 < dot (p i) (p A) := by
    have h := Thomson.DegreeHigh.plane_pair_dot hs hn₀ (rfl : dot n₀ (p i) = dot n₀ (p i)) ha₀
    nlinarith [pow_pos hσ₀ 2]
  have hup : dot (p i) (p A) < 1 := hlt i A hdist₀.1
  have hρ : 0 < 1 - dot (p i) (p A) ^ 2 := by nlinarith
  have hcross : ∀ g ∈ T, crossC p i A g ≠ 0 := by
    intro g hg
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hia, hib, hab⟩ := rot_distinct hrg (hcorner g hgfs)
    obtain ⟨n, hn, hσ, hna, hnb, -⟩ := support_rot hrg (hm.supports g hgfs)
    have hdet := det3_ne_zero (p i) (p (others g i).1) (p (others g i).2) n (unit_dot hs i)
      (unit_dot hs _) (unit_dot hs _) hn hσ hna hnb (hlt _ _ hia) (hlt _ _ hib) (hlt _ _ hab)
    have hfc := frame_cross (p i) (p A) (p (others g i).1) (p (others g i).2) (unit_dot hs i)
      (unit_dot hs A)
    unfold crossC Xc Yc
    rw [hfc]
    exact mul_ne_zero hρ.ne' hdet
  set α₀ := Complex.arg ⟨(orientC p i A f₀).1, (orientC p i A f₀).2.1⟩ with hα₀
  have key := arcs_sum_le T (fun t => (Real.cos t, Real.sin t))
    (fun t => by simp only [Real.cos_add_two_pi, Real.sin_add_two_pi]) (coneC p i A)
    (fun g => startAngle α₀ (orientC p i A g).1 (orientC p i A g).2.1)
    (fun g => gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
      (orientC p i A g).2.2.2) f₀ hf₀ ?_ ?_ ?_ ?_
  · calc ∑ g ∈ T, Real.arccos (cosGap p i (others g i).1 (others g i).2)
        = ∑ g ∈ T, gapAngle (orientC p i A g).1 (orientC p i A g).2.1 (orientC p i A g).2.2.1
            (orientC p i A g).2.2.2 :=
          Finset.sum_congr rfl (fun g _ => (orient_gap hs i A g hρ).symm)
      _ ≤ 2 * π := key
  · intro g hg
    have hst : startAngle α₀ (orientC p i A f₀).1 (orientC p i A f₀).2.1 = α₀ := by
      unfold startAngle
      rw [← hα₀]
      exact toIcoMod_eq_self Real.two_pi_pos |>.mpr ⟨le_refl _, by linarith [Real.two_pi_pos]⟩
    have hmem := (vec_arc α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))).2.2.1
    dsimp only
    rw [hst]
    exact ⟨hmem.1, hmem.2⟩
  · intro g hg
    have hv := vec_arc α₀ _ _ _ _ (orient_pos p i A g (hcross g hg))
    exact ⟨hv.1, by linarith [hv.2.1, Real.pi_pos]⟩
  · intro g hg t ht
    exact orient_arc p i A g (hcross g hg) α₀ t ht
  · intro g hg h hh hne
    rw [Set.disjoint_left]
    rintro z ⟨s, t, hs0, ht0, hz1, hz2⟩ ⟨s', t', hs0', ht0', hz1', hz2'⟩
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hhfs, hrh⟩ := memT h hh
    exact hne (cone_disjoint hs hm hρ hgfs hhfs hrg hrh hs0 ht0 hs0' ht0'
      (hz1.symm.trans hz1') (hz2.symm.trans hz2'))

end Thomson.Sectors



/-!
# Degree 9: trigonometric constants and the planar gap inequalities

Claude, 2026-12-10. Constants: pair cap `M = 283449/500000`, covering radius `< 51.5°`
(`cos ≥ 6222/10000`), face gap `> 38.9°` (`cos < 778/1000`), same-half gap `> 49°`
(`cos < 655/1000`), colatitude split `cos = 3/16`. The product hints for `linarith` were found by
an LP over products of the box constraints (generated by `tools/gen_local.py`).
No `sorry`, no `native_decide`, no new axioms.
-/

namespace Thomson.Degree9Const
open Real

theorem pi_lo : (3141592/1000000 : ℝ) < π := by
  have := Real.pi_gt_d6; norm_num at this ⊢; linarith
theorem pi_hi : π < (3141593/1000000 : ℝ) := by
  have := Real.pi_lt_d6; norm_num at this ⊢; linarith
theorem sqrt2_lo : (14142135/10000000 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem cos_lb_radius : (6222/10000 : ℝ) ≤ Real.cos (103/2 * π / 180) := by
  have e : 103/2 * π / 180 = π/4 + 13*π/360 := by ring
  rw [e, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hp1 := pi_lo
  have hp2 := pi_hi
  have hy0 : 0 < 13*π/360 := by positivity
  have hyu : 13*π/360 < 113447/1000000 := by linarith
  have hc : 1 - (13*π/360)^2/2 ≤ Real.cos (13*π/360) := Real.one_sub_sq_div_two_le_cos
  have hsn := Real.sin_lt hy0
  have hy2 : (13*π/360)^2 < 128703/10000000 := by nlinarith
  have hd : (8801/10000 : ℝ) ≤ Real.cos (13*π/360) - Real.sin (13*π/360) := by linarith
  have h2 := sqrt2_lo
  nlinarith [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 2)]

theorem cos_lb_theta1 : (778/1000 : ℝ) ≤ Real.cos (389 * π / 1800) := by
  have e : 389 * π / 1800 = π/4 - 61*π/1800 := by ring
  rw [e, Real.cos_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hp1 := pi_lo
  have hp2 := pi_hi
  have hy0 : 0 < 61*π/1800 := by positivity
  have hyl : 10646/100000 < 61*π/1800 := by linarith
  have hyu : 61*π/1800 < 1064651/10000000 := by linarith
  have hc : 1 - (61*π/1800)^2/2 ≤ Real.cos (61*π/1800) := Real.one_sub_sq_div_two_le_cos
  have hsn := Real.sin_gt_sub_cube hy0 (by linarith)
  have hy2 : (61*π/1800)^2 < 11334820/1000000000 := by nlinarith
  have hy3 : (61*π/1800)^3 < 1206800/1000000000 := by nlinarith
  have hd : (11004/10000 : ℝ) ≤ Real.cos (61*π/1800) + Real.sin (61*π/1800) := by linarith
  have h2 := sqrt2_lo
  nlinarith [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 2)]

theorem cos_lb_theta2 : (655/1000 : ℝ) ≤ Real.cos (49 * π / 180) := by
  have e : 49 * π / 180 = π/4 + π/45 := by ring
  rw [e, Real.cos_add, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hp1 := pi_lo
  have hp2 := pi_hi
  have hy0 : 0 < π/45 := by positivity
  have hyu : π/45 < 698132/10000000 := by linarith
  have hc : 1 - (π/45)^2/2 ≤ Real.cos (π/45) := Real.one_sub_sq_div_two_le_cos
  have hsn := Real.sin_lt hy0
  have hy2 : (π/45)^2 < 48740/10000000 := by nlinarith
  have hd : (9275/10000 : ℝ) ≤ Real.cos (π/45) - Real.sin (π/45) := by linarith
  have h2 := sqrt2_lo
  nlinarith [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg 2)]

/-- `cos (r°) ≥ 6222/10000` for `0 ≤ r < 51.5`. -/
theorem cos_radius_ge {r : ℝ} (h0 : 0 ≤ r) (hR : r < 103/2) :
    (6222/10000 : ℝ) ≤ Real.cos (r * π / 180) := by
  have hp := Real.pi_pos
  refine le_trans cos_lb_radius (Real.cos_le_cos_of_nonneg_of_le_pi ?_ ?_ ?_)
  · positivity
  · nlinarith
  · nlinarith

theorem lt_arccos_of_lt_cos {θ x : ℝ} (h0 : 0 ≤ θ) (hπ : θ < π) (hx : x < Real.cos θ) :
    θ < Real.arccos x := by
  by_cases hx1 : -1 ≤ x
  · have h := Real.strictAntiOn_arccos ⟨hx1, (hx.trans_le (Real.cos_le_one θ)).le⟩
      ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ hx
    rwa [Real.arccos_cos h0 hπ.le] at h
  · rw [Real.arccos_of_le_neg_one (le_of_lt (not_le.mp hx1))]; exact hπ

theorem lt_k_sqrt {X S k : ℝ} (hk : 0 < k) (hS : 0 ≤ S) (h : X ^ 2 < k ^ 2 * S) : X < k * √S := by
  have e : (k * √S) ^ 2 = k ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS]
  exact (abs_lt.mp (abs_lt_of_sq_lt_sq (by rw [e]; exact h) (by positivity))).2

/-- ③: tangent gap of a face whose plane has height `σ ≥ 6222/10000`. -/
theorem face_gap_poly (u v w σ : ℝ) (hu0 : -2258/10000 ≤ u) (hu1 : u ≤ 283449/500000)
    (hv0 : -2258/10000 ≤ v) (hv1 : v ≤ 283449/500000) (hw : w ≤ 283449/500000) (hσ : 6222/10000 ≤ σ)
    (hid : ((1 - u^2) * (1 - v^2) - (w - u*v)^2) * (1 - σ^2) = 2 * σ^2 * (1-u) * (1-v) * (1-w))
    (hG : 0 ≤ (1 - u^2) * (1 - v^2) - (w - u*v)^2) :
    w - u*v < 778/1000 * √((1 - u^2) * (1 - v^2)) := by
  have hA : 0 < 1 - u := by linarith
  have hB : 0 < 1 - v := by linarith
  have hA' : 0 < 1 + u := by linarith
  have hB' : 0 < 1 + v := by linarith
  have hAB : 0 < (1-u)*(1-v) := mul_pos hA hB
  have hS : 0 < (1 - u^2) * (1 - v^2) := by
    have e : (1 - u^2) * (1 - v^2) = ((1-u)*(1-v)) * ((1+u)*(1+v)) := by ring
    rw [e]; exact mul_pos hAB (mul_pos hA' hB')
  have hσ2 : (6222/10000:ℝ)^2 ≤ σ^2 := by nlinarith
  have hGK : ((1 - u^2) * (1 - v^2) - (w - u*v)^2) * (1 - (6222/10000)^2) ≥
      2 * (6222/10000)^2 * (1 - 283449/500000) * ((1-u)*(1-v)) := by
    have h1 : ((1 - u^2) * (1 - v^2) - (w - u*v)^2) * (1 - (6222/10000:ℝ)^2) ≥
        ((1 - u^2) * (1 - v^2) - (w - u*v)^2) * (1 - σ^2) := by
      nlinarith [mul_le_mul_of_nonneg_left hσ2 hG]
    have h2 : σ^2 * (1 - w) ≥ (6222/10000)^2 * (1 - 283449/500000) :=
      mul_le_mul hσ2 (by linarith) (by norm_num) (sq_nonneg σ)
    nlinarith [mul_le_mul_of_nonneg_left h2 hAB.le]
  rcases le_or_gt ((1+u)*(1+v)) (1385/1000) with hQ | hQ
  · have hsq : (w - u*v)^2 < (778/1000)^2 * ((1 - u^2) * (1 - v^2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hQ hAB.le]
    exact lt_k_sqrt (by norm_num) hS.le hsq
  · have h1 : 0 ≤ 283449/500000 - u := by linarith
    have h2 : 0 ≤ 283449/500000 - v := by linarith
    have h3 : 0 ≤ u + 2258/10000 := by linarith
    have h4 : 0 ≤ v + 2258/10000 := by linarith
    have h5 : 0 ≤ (1+u)*(1+v) - 1385/1000 := by linarith
    have hY : (283449/500000 - u*v)^2 < (778/1000)^2 * ((1 - u^2) * (1 - v^2)) := by
      linarith [mul_nonneg (mul_nonneg h4 h4) h5, mul_nonneg (mul_nonneg h2 h4) h5, mul_nonneg (mul_nonneg h2 h3) h5, mul_nonneg (mul_nonneg h1 h4) h5, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h4) h4, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h3, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h2) h4, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h2) h2, mul_nonneg (mul_nonneg (mul_nonneg h1 h1) h2) h3]
    have hY' := lt_k_sqrt (by norm_num) hS.le hY
    linarith

/-- ② (upper half): both colatitude cosines in `[3/16, M]`. -/
theorem half_gap_upper (u v w : ℝ) (hu0 : 3/16 ≤ u) (hu1 : u ≤ 283449/500000) (hv0 : 3/16 ≤ v)
    (hv1 : v ≤ 283449/500000) (hw : w ≤ 283449/500000) :
    w - u*v < 655/1000 * √((1 - u^2) * (1 - v^2)) := by
  have hS : 0 ≤ (1 - u^2) * (1 - v^2) := by
    have : 0 ≤ 1 - u^2 := by nlinarith
    have : 0 ≤ 1 - v^2 := by nlinarith
    positivity
  have h1 : 0 ≤ 283449/500000 - u := by linarith
  have h2 : 0 ≤ 283449/500000 - v := by linarith
  have h3 : 0 ≤ u - 3/16 := by linarith
  have h4 : 0 ≤ v - 3/16 := by linarith
  have hY : (283449/500000 - u*v)^2 < (655/1000)^2 * ((1 - u^2) * (1 - v^2)) := by
    linarith [mul_nonneg h3 h4, mul_nonneg h2 h4, mul_nonneg (mul_nonneg h2 h3) h4, mul_nonneg (mul_nonneg (mul_nonneg h2 h3) h3) h4, mul_nonneg h1 h3, mul_nonneg (mul_nonneg h1 h3) h4, mul_nonneg h1 h2]
  have hY' := lt_k_sqrt (by norm_num) hS hY
  linarith

/-- ② (lower half): both colatitude cosines in `[-0.2258, 3/16]`. -/
theorem half_gap_lower (u v w : ℝ) (hu0 : -2258/10000 ≤ u) (hu1 : u ≤ 3/16)
    (hv0 : -2258/10000 ≤ v) (hv1 : v ≤ 3/16) (hw : w ≤ 283449/500000) :
    w - u*v < 655/1000 * √((1 - u^2) * (1 - v^2)) := by
  have hS : 0 ≤ (1 - u^2) * (1 - v^2) := by
    have : 0 ≤ 1 - u^2 := by nlinarith
    have : 0 ≤ 1 - v^2 := by nlinarith
    positivity
  have h1 : 0 ≤ 3/16 - u := by linarith
  have h2 : 0 ≤ 3/16 - v := by linarith
  have h3 : 0 ≤ u + 2258/10000 := by linarith
  have h4 : 0 ≤ v + 2258/10000 := by linarith
  have hY : (283449/500000 - u*v)^2 < (655/1000)^2 * ((1 - u^2) * (1 - v^2)) := by
    linarith [mul_nonneg (mul_nonneg (mul_nonneg h3 h4) h4) h4, mul_nonneg (mul_nonneg h2 h3) h4, mul_nonneg (mul_nonneg (mul_nonneg h2 h3) h4) h4, mul_nonneg (mul_nonneg h2 h2) h4, mul_nonneg (mul_nonneg h1 h3) h4, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) h4, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h2) h3, mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h2) h2, mul_nonneg (mul_nonneg (mul_nonneg h1 h1) h2) h4]
  have hY' := lt_k_sqrt (by norm_num) hS hY
  linarith

end Thomson.Degree9Const


/-! ## Degree 9: counting faces around a site, and the contradiction -/

namespace Thomson.Degree9
open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang
open Thomson.Frame3D Thomson.AngleArc Thomson.Sectors Thomson.Degree9Const Real

/-- Counting: if every one of nine link vertices lies on at least two faces, then either there are
at least ten faces, or there are at least nine and some face has both other corners on the same
side of `hpos`. -/
theorem count_lemma {T : Finset ThreePhysicalGraphs.Face} {N : Finset (Fin 11)}
    (a b : ThreePhysicalGraphs.Face → Fin 11) (hpos : Fin 11 → Prop)
    (hab : ∀ g ∈ T, a g ∈ N ∧ b g ∈ N ∧ a g ≠ b g)
    (hdeg : ∀ j ∈ N, 2 ≤ (T.filter (fun g => a g = j ∨ b g = j)).card)
    (hN : N.card = 9) :
    10 ≤ T.card ∨ (9 ≤ T.card ∧ ∃ g ∈ T, (hpos (a g) ↔ hpos (b g))) := by
  classical
  have dc : ∀ H : Finset (Fin 11), ∑ j ∈ H, (T.filter (fun g => a g = j ∨ b g = j)).card =
      ∑ g ∈ T, (H.filter (fun j => a g = j ∨ b g = j)).card := by
    intro H
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have low : ∀ H ⊆ N, 2 * H.card ≤ ∑ j ∈ H, (T.filter (fun g => a g = j ∨ b g = j)).card := by
    intro H hH
    have h := Finset.card_nsmul_le_sum H (fun j => (T.filter (fun g => a g = j ∨ b g = j)).card) 2
      (fun j hj => hdeg j (hH hj))
    rw [smul_eq_mul] at h
    omega
  have two : ∀ g ∈ T, (N.filter (fun j => a g = j ∨ b g = j)).card ≤ 2 := by
    intro g _
    calc (N.filter (fun j => a g = j ∨ b g = j)).card
        ≤ ({a g, b g} : Finset (Fin 11)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter] at hj
          rcases hj.2 with h | h <;> simp [h]
      _ ≤ 2 := Finset.card_le_two
  have h9 : 9 ≤ T.card := by
    have h1 := low N (subset_refl _)
    rw [dc N] at h1
    have h2 : ∑ g ∈ T, (N.filter (fun j => a g = j ∨ b g = j)).card ≤ ∑ g ∈ T, 2 :=
      Finset.sum_le_sum two
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  by_cases hex : ∃ g ∈ T, (hpos (a g) ↔ hpos (b g))
  · exact Or.inr ⟨h9, hex⟩
  · left
    have hex' : ∀ g ∈ T, ¬ (hpos (a g) ↔ hpos (b g)) := fun g hg h => hex ⟨g, hg, h⟩
    have one : ∀ q : Fin 11 → Prop, (∀ g ∈ T, ¬ (q (a g) ∧ q (b g))) →
        ∀ g ∈ T, ((N.filter q).filter (fun j => a g = j ∨ b g = j)).card ≤ 1 := by
      intro q hq g hg
      apply Finset.card_le_one.mpr
      intro x hx y hy
      simp only [Finset.mem_filter] at hx hy
      rcases hx.2 with hxa | hxb <;> rcases hy.2 with hya | hyb
      · rw [← hxa, ← hya]
      · exact (hq g hg ⟨by rw [hxa]; exact hx.1.2, by rw [hyb]; exact hy.1.2⟩).elim
      · exact (hq g hg ⟨by rw [hya]; exact hy.1.2, by rw [hxb]; exact hx.1.2⟩).elim
      · rw [← hxb, ← hyb]
    have bound : ∀ q : Fin 11 → Prop, (∀ g ∈ T, ¬ (q (a g) ∧ q (b g))) →
        2 * (N.filter q).card ≤ T.card := by
      intro q hq
      have h1 := low (N.filter q) (Finset.filter_subset _ _)
      rw [dc] at h1
      have h2 : ∑ g ∈ T, ((N.filter q).filter (fun j => a g = j ∨ b g = j)).card ≤ ∑ g ∈ T, 1 :=
        Finset.sum_le_sum (one q hq)
      rw [Finset.sum_const, smul_eq_mul, mul_one] at h2
      omega
    have hA := bound hpos (fun g hg h => hex' g hg ⟨fun _ => h.2, fun _ => h.1⟩)
    have hB := bound (fun j => ¬ hpos j)
      (fun g hg h => hex' g hg ⟨fun h1 => absurd h1 h.1, fun h2 => absurd h2 h.2⟩)
    have hsplit : (N.filter hpos).card + (N.filter (fun j => ¬ hpos j)).card = N.card :=
      Finset.card_filter_add_card_filter_not _
    have hA' : 2 * (N.filter hpos).card ≤ T.card := by convert hA
    have hB' : 2 * (N.filter (fun j => ¬ hpos j)).card ≤ T.card := by convert hB
    omega

theorem card_pair_le' (x y : Fin 11) : ({x, y} : Finset (Fin 11)).card ≤ 2 := Finset.card_le_two

theorem corners_of_card3 {f : ThreePhysicalGraphs.Face} (h : (faceToFinset f).card = 3) :
    f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.1 ≠ f.2.2 := by
  obtain ⟨x, y, z⟩ := f
  simp only [faceToFinset] at h
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
  · dsimp only at e; subst e
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at h
    have := card_pair_le' x z; omega
  · dsimp only at e; subst e
    rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self y)] at h
    have := card_pair_le' x y; omega
  · dsimp only at e; subst e
    rw [Finset.insert_eq_of_mem (by simp : x ∈ ({y, x} : Finset (Fin 11)))] at h
    have := card_pair_le' y x; omega

theorem hasVertex_iff (g : ThreePhysicalGraphs.Face) (x : Fin 11) :
    hasVertex g x = true ↔ x ∈ faceToFinset g := by
  obtain ⟨p, q, r⟩ := g
  simp only [hasVertex, faceToFinset, Bool.or_eq_true, beq_iff_eq, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ((h | h) | h) <;> simp [h]
  · rintro (h | h | h) <;> simp [h]

theorem rot_mem {g : ThreePhysicalGraphs.Face} {i a b : Fin 11} (hr : Rot g i a b) (x : Fin 11) :
    x ∈ faceToFinset g ↔ x = i ∨ x = a ∨ x = b := by
  rcases hr with rfl | rfl | rfl <;> simp only [faceToFinset, Finset.mem_insert,
    Finset.mem_singleton] <;> tauto

theorem mem_neighbors (fs : List ThreePhysicalGraphs.Face) (i j : Fin 11) :
    j ∈ neighbors fs i ↔ i ≠ j ∧ ∃ f ∈ fs, hasVertex f i = true ∧ hasVertex f j = true := by
  simp only [neighbors, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    bne_iff_ne, ne_eq, List.any_eq_true]

/-- **Degree 9 is impossible.** Eleven unit sites with pairwise dots at most `283449/500000`,
covering radius below `51.5°`, and a boundary mesh that is a simplicial-sphere triangulation:
no site has exactly nine link neighbours. -/
theorem degree_ne_nine {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ 283449/500000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103/2) (i : Fin 11) :
    (neighbors fs i).card ≠ 9 := by
  intro h9
  have hlt : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) < 1 := fun j k h => by
    linarith [hcap j k h]
  have hmemF : ∀ g ∈ fs, faceToFinset g ∈ listToTriangulation fs := fun g hg =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2 := fun g hg =>
    corners_of_card3 (ht.2.all_triangles _ (hmemF g hg))
  have hsum := angle_sum_le hs hm hlt hcorner i
  set T := (fs.filter (fun g => hasVertex g i)).toFinset with hT
  have memT : ∀ g ∈ T, g ∈ fs ∧ Rot g i (others g i).1 (others g i).2 := by
    intro g hg
    rw [hT, List.mem_toFinset, List.mem_filter] at hg
    refine ⟨hg.1, rot_others g i ?_⟩
    have h2 := hg.2
    simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at h2
    tauto
  have hc : (6222/10000 : ℝ) ≤ Real.cos (r * π / 180) := cos_radius_ge hr.1 hR
  -- per-face angle bounds
  have face : ∀ g ∈ T, 389 * π / 1800 < Real.arccos (cosGap p i (others g i).1 (others g i).2) ∧
      ((3/16 ≤ dot (p i) (p (others g i).1) ↔ 3/16 ≤ dot (p i) (p (others g i).2)) →
        49 * π / 180 < Real.arccos (cosGap p i (others g i).1 (others g i).2)) := by
    intro g hg
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hia, hib, hab⟩ := rot_distinct hrg (hcorner g hgfs)
    obtain ⟨n, hn, hσ0, hna, hnb, hup⟩ := support_rot hrg (hm.supports g hgfs)
    have hσ : (6222/10000 : ℝ) ≤ dot n (p i) := le_trans hc (Thomson.DegreeHigh.height_ge hr hn hup)
    have hua := Thomson.DegreeHigh.plane_pair_dot hs hn (rfl : dot n (p i) = dot n (p i)) hna
    have hub := Thomson.DegreeHigh.plane_pair_dot hs hn (rfl : dot n (p i) = dot n (p i)) hnb
    have hσ2 : (6222/10000 : ℝ) ^ 2 ≤ dot n (p i) ^ 2 := by nlinarith
    have hu0 : -2258/10000 ≤ dot (p i) (p (others g i).1) := by nlinarith
    have hv0 : -2258/10000 ≤ dot (p i) (p (others g i).2) := by nlinarith
    have hu1 := hcap i _ hia
    have hv1 := hcap i _ hib
    have hw1 := hcap _ _ hab
    have hid := gram_height (p i) (p (others g i).1) (p (others g i).2) n (unit_dot hs i)
      (unit_dot hs _) (unit_dot hs _) hn hna hnb
    have hG := gram_nonneg (p i) (p (others g i).1) (p (others g i).2) (unit_dot hs i)
      (unit_dot hs _) (unit_dot hs _)
    have hdu : 0 < 1 - dot (p i) (p (others g i).1) ^ 2 := by nlinarith
    have hdv : 0 < 1 - dot (p i) (p (others g i).2) ^ 2 := by nlinarith
    have hden : 0 < √(1 - dot (p i) (p (others g i).1) ^ 2) *
        √(1 - dot (p i) (p (others g i).2) ^ 2) :=
      mul_pos (Real.sqrt_pos.mpr hdu) (Real.sqrt_pos.mpr hdv)
    have toCos : ∀ k : ℝ, dot (p (others g i).1) (p (others g i).2) -
        dot (p i) (p (others g i).1) * dot (p i) (p (others g i).2) <
        k * √((1 - dot (p i) (p (others g i).1) ^ 2) * (1 - dot (p i) (p (others g i).2) ^ 2)) →
        cosGap p i (others g i).1 (others g i).2 < k := by
      intro k hk
      rw [Real.sqrt_mul hdu.le] at hk
      unfold cosGap
      rw [div_lt_iff₀ hden]
      linarith
    have hpi := Real.pi_pos
    refine ⟨?_, fun hsame => ?_⟩
    · have h1 := toCos _ (face_gap_poly _ _ _ _ hu0 hu1 hv0 hv1 hw1 hσ hid hG)
      exact lt_arccos_of_lt_cos (by positivity) (by nlinarith) (lt_of_lt_of_le h1 cos_lb_theta1)
    · have hk : cosGap p i (others g i).1 (others g i).2 < 655/1000 := by
        by_cases hup' : (3/16 : ℝ) ≤ dot (p i) (p (others g i).1)
        · exact toCos _ (half_gap_upper _ _ _ hup' hu1 (hsame.mp hup') hv1 hw1)
        · have hv' : ¬ (3/16 : ℝ) ≤ dot (p i) (p (others g i).2) := fun h => hup' (hsame.mpr h)
          exact toCos _ (half_gap_lower _ _ _ hu0 (le_of_lt (not_le.mp hup')) hv0
            (le_of_lt (not_le.mp hv')) hw1)
      exact lt_arccos_of_lt_cos (by positivity) (by nlinarith) (lt_of_lt_of_le hk cos_lb_theta2)
  -- the two other corners of each face are distinct link vertices
  have hab : ∀ g ∈ T, (others g i).1 ∈ neighbors fs i ∧ (others g i).2 ∈ neighbors fs i ∧
      (others g i).1 ≠ (others g i).2 := by
    intro g hg
    obtain ⟨hgfs, hrg⟩ := memT g hg
    obtain ⟨hia, hib, hab⟩ := rot_distinct hrg (hcorner g hgfs)
    have hi : hasVertex g i = true := (hasVertex_iff g i).mpr ((rot_mem hrg i).mpr (Or.inl rfl))
    refine ⟨(mem_neighbors fs i _).mpr ⟨hia, g, hgfs, hi, ?_⟩,
      (mem_neighbors fs i _).mpr ⟨hib, g, hgfs, hi, ?_⟩, hab⟩
    · exact (hasVertex_iff g _).mpr ((rot_mem hrg _).mpr (Or.inr (Or.inl rfl)))
    · exact (hasVertex_iff g _).mpr ((rot_mem hrg _).mpr (Or.inr (Or.inr rfl)))
  -- every link vertex lies on two faces through `i` (edges of a simplicial sphere)
  have hdeg : ∀ j ∈ neighbors fs i,
      2 ≤ (T.filter (fun g => (others g i).1 = j ∨ (others g i).2 = j)).card := by
    intro j hj
    obtain ⟨hij, f, hf, hfi, hfj⟩ := (mem_neighbors fs i j).mp hj
    have he : ({i, j} : Finset (Fin 11)) ∈ edges (listToTriangulation fs) := by
      rw [mem_edges_iff]
      refine ⟨faceToFinset f, hmemF f hf, ?_, Finset.card_pair hij⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hasVertex_iff f _).mp hfi
      · exact (hasVertex_iff f _).mp hfj
    obtain ⟨X, Y, hXY, hXYe⟩ := Finset.card_eq_two.mp (ht.2.edge_two_faces _ he)
    have hX : X ∈ incidentFaces (listToTriangulation fs) {i, j} := by rw [hXYe]; simp
    have hY : Y ∈ incidentFaces (listToTriangulation fs) {i, j} := by rw [hXYe]; simp
    simp only [incidentFaces, Finset.mem_filter] at hX hY
    have inT : ∀ g ∈ fs, ({i, j} : Finset (Fin 11)) ⊆ faceToFinset g →
        g ∈ T.filter (fun g => (others g i).1 = j ∨ (others g i).2 = j) := by
      intro g hg hsub
      have hi : i ∈ faceToFinset g := hsub (by simp)
      have hj' : j ∈ faceToFinset g := hsub (by simp)
      have hgT : g ∈ T := by
        rw [hT, List.mem_toFinset, List.mem_filter]
        exact ⟨hg, (hasVertex_iff g i).mpr hi⟩
      refine Finset.mem_filter.mpr ⟨hgT, ?_⟩
      rcases (rot_mem (memT g hgT).2 j).mp hj' with h | h | h
      · exact absurd h.symm hij
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    obtain ⟨g1, hg1, hX1⟩ := List.mem_map.mp (List.mem_toFinset.mp hX.1)
    obtain ⟨g2, hg2, hY2⟩ := List.mem_map.mp (List.mem_toFinset.mp hY.1)
    have hne : g1 ≠ g2 := fun h => hXY (by rw [← hX1, ← hY2, h])
    exact Finset.one_lt_card.mpr ⟨g1, inT g1 hg1 (hX1 ▸ hX.2), g2, inT g2 hg2 (hY2 ▸ hY.2), hne⟩
  -- combine
  rcases count_lemma (T := T) (N := neighbors fs i) (fun g => (others g i).1)
      (fun g => (others g i).2) (fun j => (3/16 : ℝ) ≤ dot (p i) (p j)) hab hdeg h9 with
    h10 | ⟨h9T, g, hgT, hsame⟩
  · have hle : ∑ g ∈ T, (389 * π / 1800) ≤
        ∑ g ∈ T, Real.arccos (cosGap p i (others g i).1 (others g i).2) :=
      Finset.sum_le_sum (fun g hg => (face g hg).1.le)
    rw [Finset.sum_const, nsmul_eq_mul] at hle
    have h10' : (10 : ℝ) ≤ T.card := by exact_mod_cast h10
    have hm10 := mul_le_mul_of_nonneg_right h10' (by positivity : (0:ℝ) ≤ 389 * π / 1800)
    nlinarith [Real.pi_pos]
  · rw [← Finset.add_sum_erase T _ hgT] at hsum
    have h1 := (face g hgT).2 hsame
    have hle : ∑ x ∈ T.erase g, (389 * π / 1800) ≤
        ∑ x ∈ T.erase g, Real.arccos (cosGap p i (others x i).1 (others x i).2) :=
      Finset.sum_le_sum (fun x hx => (face x (Finset.mem_of_mem_erase hx)).1.le)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hgT] at hle
    have h8 : (8 : ℝ) ≤ ((T.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 8 ≤ T.card - 1)
    have hm8 := mul_le_mul_of_nonneg_right h8 (by positivity : (0:ℝ) ≤ 389 * π / 1800)
    nlinarith [Real.pi_pos]

end Thomson.Degree9

#print axioms Thomson.Degree9.count_lemma
#print axioms Thomson.Degree9.degree_ne_nine

namespace Thomson.Degree9
open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang

/-- **Degrees 9 and 10 excluded.** Under the same hypotheses every link has at most eight vertices. -/
theorem degree_le_eight {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ 283449/500000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103/2) (i : Fin 11) :
    (neighbors fs i).card ≤ 8 := by
  have h1 := Thomson.DegreeHigh.degree_le_nine_mesh hs hm hr hR i
  have h2 := degree_ne_nine hs hm ht hcap hr hR i
  omega

end Thomson.Degree9

#print axioms Thomson.Degree9.degree_le_eight

/-!
# Generic machinery for angle certificates (Claude, 2026-12-10)

Rational intervals, trigonometric monomials in `(cos α, sin α, cos β, sin β, cos γ, sin γ)`, their
derivatives along each angle, sound interval evaluation, and the cell bound
`F ≤ max(corners) + Σ K h² / 8` from lower bounds on second derivatives.
No `sorry`, no `native_decide`, no new axioms.
-/

namespace Thomson.AngleCert
open Real Set

/-! ### Rational intervals -/

structure Iv where
  lo : ℚ
  hi : ℚ

def Iv.mem (I : Iv) (x : ℝ) : Prop := ((I.lo : ℝ)) ≤ x ∧ x ≤ (I.hi : ℝ)

def Iv.add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Iv.neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩
def Iv.mul (I J : Iv) : Iv :=
  ⟨min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)),
   max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))⟩
def Iv.pow (I : Iv) : ℕ → Iv
  | 0 => ⟨1, 1⟩
  | n + 1 => (I.pow n).mul I

theorem Iv.add_mem {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [Iv.mem, Iv.add, Rat.cast_add]; constructor <;> linarith

theorem Iv.neg_mem {I : Iv} {x : ℝ} (hx : I.mem x) : I.neg.mem (-x) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [Iv.mem, Iv.neg, Rat.cast_neg]; constructor <;> linarith

theorem between_mul_right {a b x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (a * y) (b * y) ≤ x * y ∧ x * y ≤ max (a * y) (b * y) := by
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 hy),
      (mul_le_mul_of_nonneg_right h2 hy).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 hy),
      (mul_le_mul_of_nonpos_right h1 hy).trans (le_max_left _ _)⟩

theorem between_mul_left {a b x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) :
    min (y * a) (y * b) ≤ y * x ∧ y * x ≤ max (y * a) (y * b) := by
  have := between_mul_right (y := y) h1 h2
  simp only [mul_comm y] ; exact this

theorem Iv.mul_mem {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [Iv.mem, Iv.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  obtain ⟨A1, A2⟩ := between_mul_right (y := y) h1 h2
  obtain ⟨B1, B2⟩ := between_mul_left (y := (I.lo : ℝ)) h3 h4
  obtain ⟨C1, C2⟩ := between_mul_left (y := (I.hi : ℝ)) h3 h4
  constructor
  · calc min (min ((I.lo:ℝ) * J.lo) ((I.lo:ℝ) * J.hi)) (min ((I.hi:ℝ) * J.lo) ((I.hi:ℝ) * J.hi))
        ≤ min ((I.lo:ℝ) * y) ((I.hi:ℝ) * y) := min_le_min B1 C1
      _ ≤ x * y := A1
  · calc x * y ≤ max ((I.lo:ℝ) * y) ((I.hi:ℝ) * y) := A2
      _ ≤ max (max ((I.lo:ℝ) * J.lo) ((I.lo:ℝ) * J.hi)) (max ((I.hi:ℝ) * J.lo) ((I.hi:ℝ) * J.hi)) :=
        max_le_max B2 C2

theorem Iv.pow_mem {I : Iv} {x : ℝ} (hx : I.mem x) (n : ℕ) : (I.pow n).mem (x ^ n) := by
  induction n with
  | zero => simp [Iv.pow, Iv.mem]
  | succ n ih => rw [pow_succ]; exact Iv.mul_mem ih hx

theorem Iv.const_mem (q : ℚ) : (⟨q, q⟩ : Iv).mem (q : ℝ) := ⟨le_refl _, le_refl _⟩

/-! ### Trigonometric monomials -/

/-- `c · cos α^a1 sin α^b1 · cos β^a2 sin β^b2 · cos γ^a3 sin γ^b3`. -/
structure Mono where
  c : ℚ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  a3 : ℕ
  b3 : ℕ

noncomputable def Mono.ev (m : Mono) (a b g : ℝ) : ℝ :=
  (m.c : ℝ) * (cos a ^ m.a1 * sin a ^ m.b1) * (cos b ^ m.a2 * sin b ^ m.b2) *
    (cos g ^ m.a3 * sin g ^ m.b3)

noncomputable def tev (P : List Mono) (a b g : ℝ) : ℝ := (P.map (fun m => m.ev a b g)).sum

/-- Box of intervals for the six trigonometric values. -/
structure Box where
  ca : Iv
  sa : Iv
  cb : Iv
  sb : Iv
  cg : Iv
  sg : Iv

def Box.mem (B : Box) (a b g : ℝ) : Prop :=
  B.ca.mem (cos a) ∧ B.sa.mem (sin a) ∧ B.cb.mem (cos b) ∧ B.sb.mem (sin b) ∧
    B.cg.mem (cos g) ∧ B.sg.mem (sin g)

def Mono.iv (m : Mono) (B : Box) : Iv :=
  (((⟨m.c, m.c⟩ : Iv).mul ((B.ca.pow m.a1).mul (B.sa.pow m.b1))).mul
    ((B.cb.pow m.a2).mul (B.sb.pow m.b2))).mul ((B.cg.pow m.a3).mul (B.sg.pow m.b3))

def tiv (P : List Mono) (B : Box) : Iv := P.foldr (fun m acc => (m.iv B).add acc) ⟨0, 0⟩

theorem Mono.iv_mem (m : Mono) {B : Box} {a b g : ℝ} (h : B.mem a b g) : (m.iv B).mem (m.ev a b g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact Iv.mul_mem (Iv.mul_mem (Iv.mul_mem (Iv.const_mem m.c)
    (Iv.mul_mem (Iv.pow_mem h1 _) (Iv.pow_mem h2 _)))
    (Iv.mul_mem (Iv.pow_mem h3 _) (Iv.pow_mem h4 _))) (Iv.mul_mem (Iv.pow_mem h5 _) (Iv.pow_mem h6 _))

theorem tiv_mem (P : List Mono) {B : Box} {a b g : ℝ} (h : B.mem a b g) : (tiv P B).mem (tev P a b g) := by
  induction P with
  | nil => simp [tiv, tev, Iv.mem]
  | cons m P ih =>
    simp only [tiv, List.foldr_cons, tev, List.map_cons, List.sum_cons] at ih ⊢
    exact Iv.add_mem (m.iv_mem h) ih

/-! ### Derivatives along each angle -/

def dPair (c : ℚ) (p q : ℕ) : List (ℚ × ℕ × ℕ) := [(c * (-(p : ℚ)), p - 1, q + 1), (c * (q : ℚ), p + 1, q - 1)]

def Mono.dA (m : Mono) : List Mono :=
  (dPair m.c m.a1 m.b1).map (fun x => ⟨x.1, x.2.1, x.2.2, m.a2, m.b2, m.a3, m.b3⟩)
def Mono.dB (m : Mono) : List Mono :=
  (dPair m.c m.a2 m.b2).map (fun x => ⟨x.1, m.a1, m.b1, x.2.1, x.2.2, m.a3, m.b3⟩)
def Mono.dG (m : Mono) : List Mono :=
  (dPair m.c m.a3 m.b3).map (fun x => ⟨x.1, m.a1, m.b1, m.a2, m.b2, x.2.1, x.2.2⟩)

def dA (P : List Mono) : List Mono := P.flatMap Mono.dA
def dB (P : List Mono) : List Mono := P.flatMap Mono.dB
def dG (P : List Mono) : List Mono := P.flatMap Mono.dG

theorem cs_hasDerivAt (p q : ℕ) (x : ℝ) :
    HasDerivAt (fun y => cos y ^ p * sin y ^ q)
      (-(p : ℝ) * (cos x ^ (p - 1) * sin x ^ (q + 1)) + (q : ℝ) * (cos x ^ (p + 1) * sin x ^ (q - 1))) x := by
  have h := ((Real.hasDerivAt_cos x).pow p).mul ((Real.hasDerivAt_sin x).pow q)
  convert h using 1
  simp only [Pi.pow_apply]
  ring

theorem Mono.hasDerivAt_A (m : Mono) (a b g : ℝ) :
    HasDerivAt (fun y => m.ev y b g) ((m.dA.map (fun n => n.ev a b g)).sum) a := by
  have h := ((cs_hasDerivAt m.a1 m.b1 a).const_mul (m.c : ℝ)).mul_const
    ((cos b ^ m.a2 * sin b ^ m.b2) * (cos g ^ m.a3 * sin g ^ m.b3))
  have e : (fun y => m.ev y b g) = (fun y => (m.c : ℝ) * (cos y ^ m.a1 * sin y ^ m.b1) *
      ((cos b ^ m.a2 * sin b ^ m.b2) * (cos g ^ m.a3 * sin g ^ m.b3))) := by
    funext y; simp only [Mono.ev]; ring
  rw [e]; convert h using 1
  simp only [Mono.dA, dPair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mono.ev]
  push_cast; ring

theorem Mono.hasDerivAt_B (m : Mono) (a b g : ℝ) :
    HasDerivAt (fun y => m.ev a y g) ((m.dB.map (fun n => n.ev a b g)).sum) b := by
  have h := ((cs_hasDerivAt m.a2 m.b2 b).const_mul ((m.c : ℝ) * (cos a ^ m.a1 * sin a ^ m.b1))).mul_const
    (cos g ^ m.a3 * sin g ^ m.b3)
  have e : (fun y => m.ev a y g) = (fun y => ((m.c : ℝ) * (cos a ^ m.a1 * sin a ^ m.b1)) *
      (cos y ^ m.a2 * sin y ^ m.b2) * (cos g ^ m.a3 * sin g ^ m.b3)) := by
    funext y; simp only [Mono.ev]
  rw [e]; convert h using 1
  simp only [Mono.dB, dPair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mono.ev]
  push_cast; ring

theorem Mono.hasDerivAt_G (m : Mono) (a b g : ℝ) :
    HasDerivAt (fun y => m.ev a b y) ((m.dG.map (fun n => n.ev a b g)).sum) g := by
  have h := (cs_hasDerivAt m.a3 m.b3 g).const_mul
    ((m.c : ℝ) * (cos a ^ m.a1 * sin a ^ m.b1) * (cos b ^ m.a2 * sin b ^ m.b2))
  have e : (fun y => m.ev a b y) = (fun y => ((m.c : ℝ) * (cos a ^ m.a1 * sin a ^ m.b1) *
      (cos b ^ m.a2 * sin b ^ m.b2)) * (cos y ^ m.a3 * sin y ^ m.b3)) := by
    funext y; simp only [Mono.ev]
  rw [e]; convert h using 1
  simp only [Mono.dG, dPair, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Mono.ev]
  push_cast; ring

theorem tev_hasDerivAt_A (P : List Mono) (a b g : ℝ) :
    HasDerivAt (fun y => tev P y b g) (tev (dA P) a b g) a := by
  induction P with
  | nil => simpa [tev, dA] using hasDerivAt_const a (0 : ℝ)
  | cons m P ih =>
    have h := (m.hasDerivAt_A a b g).add ih
    convert h using 1
    simp [tev, dA, List.flatMap_cons, List.map_append, List.sum_append]

theorem tev_hasDerivAt_B (P : List Mono) (a b g : ℝ) :
    HasDerivAt (fun y => tev P a y g) (tev (dB P) a b g) b := by
  induction P with
  | nil => simpa [tev, dB] using hasDerivAt_const b (0 : ℝ)
  | cons m P ih =>
    have h := (m.hasDerivAt_B a b g).add ih
    convert h using 1
    simp [tev, dB, List.flatMap_cons, List.map_append, List.sum_append]

theorem tev_hasDerivAt_G (P : List Mono) (a b g : ℝ) :
    HasDerivAt (fun y => tev P a b y) (tev (dG P) a b g) g := by
  induction P with
  | nil => simpa [tev, dG] using hasDerivAt_const g (0 : ℝ)
  | cons m P ih =>
    have h := (m.hasDerivAt_G a b g).add ih
    convert h using 1
    simp [tev, dG, List.flatMap_cons, List.map_append, List.sum_append]

/-! ### One-dimensional and cell bounds -/

theorem upper_1d {f f' f'' : ℝ → ℝ} {x0 x1 K : ℝ} (hx : x0 ≤ x1) (hK0 : 0 ≤ K)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hK : ∀ x ∈ Icc x0 x1, -K ≤ f'' x) {x : ℝ} (hxm : x ∈ Icc x0 x1) :
    f x ≤ max (f x0) (f x1) + K * (x1 - x0) ^ 2 / 8 := by
  set h : ℝ → ℝ := fun s => f s - K * ((s - x0) * (x1 - s)) / 2 with hh
  have hd1 : ∀ s, HasDerivAt h (f' s - K * (x1 + x0 - 2 * s) / 2) s := by
    intro s
    have := ((hf s).sub ((((hasDerivAt_id s).sub_const x0).mul
      ((hasDerivAt_const s x1).sub (hasDerivAt_id s))).const_mul K |>.div_const 2))
    convert this using 1
    simp only [Pi.sub_apply, Pi.mul_apply, id]; ring
  have hd2 : ∀ s, HasDerivAt (fun s => f' s - K * (x1 + x0 - 2 * s) / 2) (f'' s + K) s := by
    intro s
    have := (hf' s).sub ((((hasDerivAt_const s (x1 + x0)).sub ((hasDerivAt_id s).const_mul 2)).const_mul K).div_const 2)
    convert this using 1
    ring
  have hconv : ConvexOn ℝ (Icc x0 x1) h := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc x0 x1)
    · exact fun s _ => (hd1 s).continuousAt.continuousWithinAt
    · exact fun s _ => (hd1 s).hasDerivWithinAt
    · exact fun s _ => (hd2 s).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      linarith [hK s (Ioo_subset_Icc_self hs)]
  have hseg : x ∈ segment ℝ x0 x1 := by rw [segment_eq_Icc hx]; exact hxm
  have hle := hconv.le_on_segment (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hseg
  have e0 : h x0 = f x0 := by simp [hh]
  have e1 : h x1 = f x1 := by simp [hh]
  rw [e0, e1] at hle
  have hq : (x - x0) * (x1 - x) ≤ (x1 - x0) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * x - x0 - x1)]
  have : f x = h x + K * ((x - x0) * (x1 - x)) / 2 := by simp [hh]
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hq hK0]

/-- The function bounded by an angle certificate: `tev P α β γ - γ`. -/
noncomputable def Fval (P : List Mono) (a b g : ℝ) : ℝ := tev P a b g - g

theorem cell_bound (P : List Mono) {a0 a1 b0 b1 g0 g1 V KA KB KG : ℝ}
    (ha : a0 ≤ a1) (hb : b0 ≤ b1) (hg : g0 ≤ g1) (hKA : 0 ≤ KA) (hKB : 0 ≤ KB) (hKG : 0 ≤ KG)
    (hA : ∀ a ∈ Icc a0 a1, ∀ b ∈ Icc b0 b1, ∀ g ∈ Icc g0 g1, -KA ≤ tev (dA (dA P)) a b g)
    (hB : ∀ a ∈ Icc a0 a1, ∀ b ∈ Icc b0 b1, ∀ g ∈ Icc g0 g1, -KB ≤ tev (dB (dB P)) a b g)
    (hG : ∀ a ∈ Icc a0 a1, ∀ b ∈ Icc b0 b1, ∀ g ∈ Icc g0 g1, -KG ≤ tev (dG (dG P)) a b g)
    (hV : ∀ a ∈ ({a0, a1} : Set ℝ), ∀ b ∈ ({b0, b1} : Set ℝ), ∀ g ∈ ({g0, g1} : Set ℝ), Fval P a b g ≤ V)
    {a b g : ℝ} (hai : a ∈ Icc a0 a1) (hbi : b ∈ Icc b0 b1) (hgi : g ∈ Icc g0 g1) :
    Fval P a b g ≤ V + KA * (a1 - a0) ^ 2 / 8 + KB * (b1 - b0) ^ 2 / 8 + KG * (g1 - g0) ^ 2 / 8 := by
  -- along γ
  have stepG : ∀ a' ∈ Icc a0 a1, ∀ b' ∈ Icc b0 b1,
      Fval P a' b' g ≤ max (Fval P a' b' g0) (Fval P a' b' g1) + KG * (g1 - g0) ^ 2 / 8 := by
    intro a' ha' b' hb'
    exact upper_1d (f := fun y => Fval P a' b' y) (f' := fun y => tev (dG P) a' b' y - 1)
      (f'' := fun y => tev (dG (dG P)) a' b' y) hg hKG
      (fun y => by simpa [Fval] using (tev_hasDerivAt_G P a' b' y).sub (hasDerivAt_id y))
      (fun y => by simpa using (tev_hasDerivAt_G (dG P) a' b' y).sub_const 1)
      (fun y hy => hG a' ha' b' hb' y hy) hgi
  -- along β
  have stepB : ∀ a' ∈ Icc a0 a1, ∀ g' ∈ Icc g0 g1,
      Fval P a' b g' ≤ max (Fval P a' b0 g') (Fval P a' b1 g') + KB * (b1 - b0) ^ 2 / 8 := by
    intro a' ha' g' hg'
    exact upper_1d (f := fun y => Fval P a' y g') (f' := fun y => tev (dB P) a' y g')
      (f'' := fun y => tev (dB (dB P)) a' y g') hb hKB
      (fun y => by simpa [Fval] using (tev_hasDerivAt_B P a' y g').sub_const g')
      (fun y => tev_hasDerivAt_B (dB P) a' y g')
      (fun y hy => hB a' ha' y hy g' hg') hbi
  -- along α
  have stepA : ∀ b' ∈ Icc b0 b1, ∀ g' ∈ Icc g0 g1,
      Fval P a b' g' ≤ max (Fval P a0 b' g') (Fval P a1 b' g') + KA * (a1 - a0) ^ 2 / 8 := by
    intro b' hb' g' hg'
    exact upper_1d (f := fun y => Fval P y b' g') (f' := fun y => tev (dA P) y b' g')
      (f'' := fun y => tev (dA (dA P)) y b' g') ha hKA
      (fun y => by simpa [Fval] using (tev_hasDerivAt_A P y b' g').sub_const g')
      (fun y => tev_hasDerivAt_A (dA P) y b' g')
      (fun y hy => hA y hy b' hb' g' hg') hai
  have mem0 : ∀ {x0 x1 : ℝ}, x0 ≤ x1 → x0 ∈ Icc x0 x1 := fun h => left_mem_Icc.mpr h
  have mem1 : ∀ {x0 x1 : ℝ}, x0 ≤ x1 → x1 ∈ Icc x0 x1 := fun h => right_mem_Icc.mpr h
  have corner : ∀ a' ∈ ({a0, a1} : Set ℝ), ∀ b' ∈ ({b0, b1} : Set ℝ),
      Fval P a' b' g ≤ V + KG * (g1 - g0) ^ 2 / 8 := by
    intro a' ha' b' hb'
    have hai' : a' ∈ Icc a0 a1 := by rcases ha' with rfl | rfl <;> [exact mem0 ha; exact mem1 ha]
    have hbi' : b' ∈ Icc b0 b1 := by rcases hb' with rfl | rfl <;> [exact mem0 hb; exact mem1 hb]
    have := stepG a' hai' b' hbi'
    have c0 := hV a' ha' b' hb' g0 (by simp)
    have c1 := hV a' ha' b' hb' g1 (by simp)
    have : max (Fval P a' b' g0) (Fval P a' b' g1) ≤ V := max_le c0 c1
    linarith
  have edge : ∀ a' ∈ ({a0, a1} : Set ℝ),
      Fval P a' b g ≤ V + KG * (g1 - g0) ^ 2 / 8 + KB * (b1 - b0) ^ 2 / 8 := by
    intro a' ha'
    have hai' : a' ∈ Icc a0 a1 := by rcases ha' with rfl | rfl <;> [exact mem0 ha; exact mem1 ha]
    have := stepB a' hai' g hgi
    have c0 := corner a' ha' b0 (by simp)
    have c1 := corner a' ha' b1 (by simp)
    have : max (Fval P a' b0 g) (Fval P a' b1 g) ≤ V + KG * (g1 - g0) ^ 2 / 8 := max_le c0 c1
    linarith
  have := stepA b hbi g hgi
  have c0 := edge a0 (by simp)
  have c1 := edge a1 (by simp)
  have : max (Fval P a0 b g) (Fval P a1 b g) ≤ V + KG * (g1 - g0) ^ 2 / 8 + KB * (b1 - b0) ^ 2 / 8 :=
    max_le c0 c1
  linarith

end Thomson.AngleCert



/-! ## Faster evaluation: rounding, shared power tables, merged monomials -/

namespace Thomson.AngleCert
open Real Set

def rdn (q : ℚ) : ℚ := ((⌊q * 2 ^ 64⌋ : ℤ) : ℚ) / 2 ^ 64
def rup (q : ℚ) : ℚ := ((⌈q * 2 ^ 64⌉ : ℤ) : ℚ) / 2 ^ 64

theorem rdn_le (q : ℚ) : rdn q ≤ q := by
  unfold rdn; rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _
theorem le_rup (q : ℚ) : q ≤ rup q := by
  unfold rup; rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _

def Iv.round (I : Iv) : Iv := ⟨rdn I.lo, rup I.hi⟩

theorem Iv.round_mem {I : Iv} {x : ℝ} (h : I.mem x) : I.round.mem x := by
  obtain ⟨h1, h2⟩ := h
  have a : ((rdn I.lo : ℚ) : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast rdn_le I.lo
  have b : ((I.hi : ℚ) : ℝ) ≤ (rup I.hi : ℝ) := by exact_mod_cast le_rup I.hi
  exact ⟨a.trans h1, h2.trans b⟩

def Iv.mulR (I J : Iv) : Iv := (I.mul J).round

theorem Iv.mulR_mem {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.mulR J).mem (x * y) :=
  Iv.round_mem (Iv.mul_mem hx hy)

/-- Powers `I^0, …, I^(n-1)` (each rounded), starting from `cur`. -/
def powsFrom (I : Iv) : ℕ → Iv → List Iv
  | 0, _ => []
  | n + 1, cur => cur :: powsFrom I n (cur.mulR I)

theorem powsFrom_mem {I : Iv} {x : ℝ} (hx : I.mem x) :
    ∀ (n : ℕ) (cur : Iv) (e : ℕ), cur.mem (x ^ e) → ∀ k, k < n →
      ((powsFrom I n cur).getD k ⟨0, 0⟩).mem (x ^ (e + k)) := by
  intro n
  induction n with
  | zero => intro cur e _ k hk; omega
  | succ n ih =>
    intro cur e hc k hk
    cases k with
    | zero => simpa [powsFrom] using hc
    | succ k =>
      have := ih (cur.mulR I) (e + 1) (by rw [pow_succ]; exact Iv.mulR_mem hc hx) k (by omega)
      simpa [powsFrom, show e + 1 + k = e + (k + 1) by omega] using this

/-- Table of powers of the six trigonometric values over a box. -/
structure PowTab where
  ca : List Iv
  sa : List Iv
  cb : List Iv
  sb : List Iv
  cg : List Iv
  sg : List Iv

def pw (I : Iv) (n : ℕ) : List Iv := powsFrom I n ⟨1, 1⟩

def Box.tab (B : Box) (n : ℕ) : PowTab :=
  ⟨pw B.ca n, pw B.sa n, pw B.cb n, pw B.sb n, pw B.cg n, pw B.sg n⟩

def g0 (L : List Iv) (k : ℕ) : Iv := L.getD k ⟨0, 0⟩

theorem pw_mem {I : Iv} {x : ℝ} (hx : I.mem x) {n k : ℕ} (hk : k < n) : (g0 (pw I n) k).mem (x ^ k) := by
  have := powsFrom_mem hx n ⟨1, 1⟩ 0 (by simp [Iv.mem]) k hk
  simpa [g0, pw] using this

def Mono.ivT (m : Mono) (T : PowTab) : Iv :=
  ((((((⟨m.c, m.c⟩ : Iv).mulR (g0 T.ca m.a1)).mulR (g0 T.sa m.b1)).mulR (g0 T.cb m.a2)).mulR
    (g0 T.sb m.b2)).mulR (g0 T.cg m.a3)).mulR (g0 T.sg m.b3)

def tivT (P : List Mono) (T : PowTab) : Iv := P.foldr (fun m acc => (m.ivT T).add acc) ⟨0, 0⟩

def Mono.maxExp (m : Mono) : ℕ := max (max (max m.a1 m.b1) (max m.a2 m.b2)) (max m.a3 m.b3)
def maxExp (P : List Mono) : ℕ := P.foldr (fun m acc => max m.maxExp acc) 0

theorem tivT_mem (P : List Mono) {B : Box} {a b g : ℝ} (h : B.mem a b g) {n : ℕ}
    (hn : ∀ m ∈ P, m.maxExp < n) : (tivT P (B.tab n)).mem (tev P a b g) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  induction P with
  | nil => simp [tivT, tev, Iv.mem]
  | cons m P ih =>
    have hm := hn m (by simp)
    have hP : ∀ m' ∈ P, m'.maxExp < n := fun m' h' => hn m' (by simp [h'])
    simp only [tivT, List.foldr_cons, tev, List.map_cons, List.sum_cons] at ih ⊢
    refine Iv.add_mem ?_ (ih hP)
    simp only [Mono.maxExp, max_lt_iff] at hm
    obtain ⟨⟨⟨a1, b1⟩, ⟨a2, b2⟩⟩, ⟨a3, b3⟩⟩ := hm
    have e : m.ev a b g = ((((((m.c : ℝ) * cos a ^ m.a1) * sin a ^ m.b1) * cos b ^ m.a2) * sin b ^ m.b2) *
        cos g ^ m.a3) * sin g ^ m.b3 := by simp only [Mono.ev]; ring
    rw [e]
    exact Iv.mulR_mem (Iv.mulR_mem (Iv.mulR_mem (Iv.mulR_mem (Iv.mulR_mem (Iv.mulR_mem
      (Iv.const_mem m.c) (pw_mem h1 a1)) (pw_mem h2 b1)) (pw_mem h3 a2)) (pw_mem h4 b2))
      (pw_mem h5 a3)) (pw_mem h6 b3)

/-! ### Merging like monomials -/

def Mono.same (m n : Mono) : Bool :=
  m.a1 == n.a1 && m.b1 == n.b1 && m.a2 == n.a2 && m.b2 == n.b2 && m.a3 == n.a3 && m.b3 == n.b3

def insMono (m : Mono) : List Mono → List Mono
  | [] => [m]
  | n :: P => if m.same n then ⟨n.c + m.c, n.a1, n.b1, n.a2, n.b2, n.a3, n.b3⟩ :: P else n :: insMono m P

def normP (P : List Mono) : List Mono := P.foldr insMono []

theorem tev_insMono (m : Mono) (P : List Mono) (a b g : ℝ) :
    tev (insMono m P) a b g = m.ev a b g + tev P a b g := by
  induction P with
  | nil => simp [insMono, tev]
  | cons n P ih =>
    simp only [insMono]
    split_ifs with h
    · simp only [Mono.same, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      simp only [tev, List.map_cons, List.sum_cons, Mono.ev, h1, h2, h3, h4, h5, h6]
      push_cast; ring
    · simp only [tev, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

theorem tev_normP (P : List Mono) (a b g : ℝ) : tev (normP P) a b g = tev P a b g := by
  induction P with
  | nil => simp [normP, tev]
  | cons m P ih =>
    simp only [normP, List.foldr_cons] at ih ⊢
    rw [tev_insMono, ih]; simp [tev]

/-! ### Symmetry α ↔ β -/

def Mono.swap (m : Mono) : Mono := ⟨m.c, m.a2, m.b2, m.a1, m.b1, m.a3, m.b3⟩

theorem tev_swap (P : List Mono) (a b g : ℝ) : tev (P.map Mono.swap) a b g = tev P b a g := by
  induction P with
  | nil => simp [tev]
  | cons m P ih =>
    simp only [tev, List.map_cons, List.sum_cons, List.map_map] at ih ⊢
    rw [← ih]; simp only [Function.comp, Mono.swap, Mono.ev]; ring

end Thomson.AngleCert

/-! ## Integer fixed-point intervals (scale 2^64) for fast kernel evaluation -/

namespace Thomson.AngleCert
open Real Set

def SC : ℤ := 2 ^ 64

theorem SC_pos : (0 : ℝ) < (SC : ℝ) := by unfold SC; push_cast; positivity

/-- `[lo, hi]` represents the reals `x` with `lo ≤ x·2^64 ≤ hi`. -/
structure ZI where
  lo : ℤ
  hi : ℤ
deriving DecidableEq

def ZI.mem (I : ZI) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x * SC ∧ x * SC ≤ (I.hi : ℝ)

def ZI.add (I J : ZI) : ZI := ⟨I.lo + J.lo, I.hi + J.hi⟩
def ZI.neg (I : ZI) : ZI := ⟨-I.hi, -I.lo⟩
def fdivS (m : ℤ) : ℤ := m / SC
def cdivS (m : ℤ) : ℤ := -((-m) / SC)
def ZI.mul (I J : ZI) : ZI :=
  let a := I.lo * J.lo; let b := I.lo * J.hi; let c := I.hi * J.lo; let d := I.hi * J.hi
  ⟨fdivS (min (min a b) (min c d)), cdivS (max (max a b) (max c d))⟩

theorem ZI.add_mem {I J : ZI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.add J).mem (x + y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  simp only [ZI.mem, ZI.add, Int.cast_add]; constructor <;> nlinarith

theorem ZI.neg_mem {I : ZI} {x : ℝ} (hx : I.mem x) : I.neg.mem (-x) := by
  obtain ⟨h1, h2⟩ := hx
  simp only [ZI.mem, ZI.neg, Int.cast_neg]; constructor <;> nlinarith

theorem fdivS_le (m : ℤ) : ((fdivS m : ℤ) : ℝ) * SC ≤ m := by
  have h := Int.ediv_mul_le m (show SC ≠ 0 by unfold SC; positivity)
  have : ((m / SC * SC : ℤ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  simpa [fdivS] using this

theorem le_cdivS (m : ℤ) : (m : ℝ) ≤ ((cdivS m : ℤ) : ℝ) * SC := by
  have h := Int.ediv_mul_le (-m) (show SC ≠ 0 by unfold SC; positivity)
  have : (((-m) / SC * SC : ℤ) : ℝ) ≤ ((-m : ℤ) : ℝ) := by exact_mod_cast h
  simp only [cdivS, Int.cast_neg, Int.cast_mul] at this ⊢
  push_cast at this; linarith

theorem ZI.mul_mem {I J : ZI} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (I.mul J).mem (x * y) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  have hS := SC_pos
  -- real products of scaled values bracket (x y) SC^2
  have key : ∀ (p q : ℝ), p ≤ x * SC → x * SC ≤ q → ∀ (r s : ℝ), r ≤ y * SC → y * SC ≤ s →
      min (min (p * r) (p * s)) (min (q * r) (q * s)) ≤ (x * y * SC) * SC ∧
      (x * y * SC) * SC ≤ max (max (p * r) (p * s)) (max (q * r) (q * s)) := by
    intro p q hp hq r s hr hs
    have e : (x * y * SC) * SC = (x * SC) * (y * SC) := by ring
    rw [e]
    obtain ⟨A1, A2⟩ := between_mul_right (y := y * SC) hp hq
    obtain ⟨B1, B2⟩ := between_mul_left (y := p) hr hs
    obtain ⟨C1, C2⟩ := between_mul_left (y := q) hr hs
    exact ⟨le_trans (min_le_min B1 C1) A1, le_trans A2 (max_le_max B2 C2)⟩
  obtain ⟨k1, k2⟩ := key _ _ h1 h2 _ _ h3 h4
  have f1 := fdivS_le (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)))
  have f2 := le_cdivS (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))
  push_cast at f1 f2
  simp only [ZI.mem, ZI.mul]
  exact ⟨le_of_mul_le_mul_right (f1.trans k1) hS, le_of_mul_le_mul_right (k2.trans f2) hS⟩

/-- Integer powers `I^0 … I^(n-1)`. -/
def zpowsFrom (I : ZI) : ℕ → ZI → List ZI
  | 0, _ => []
  | n + 1, cur => cur :: zpowsFrom I n (cur.mul I)

def one : ZI := ⟨SC, SC⟩

theorem one_mem : one.mem 1 := by simp [ZI.mem, one]

theorem zpowsFrom_mem {I : ZI} {x : ℝ} (hx : I.mem x) :
    ∀ (n : ℕ) (cur : ZI) (e : ℕ), cur.mem (x ^ e) → ∀ k, k < n →
      ((zpowsFrom I n cur).getD k ⟨0, 0⟩).mem (x ^ (e + k)) := by
  intro n
  induction n with
  | zero => intro cur e _ k hk; omega
  | succ n ih =>
    intro cur e hc k hk
    cases k with
    | zero => simpa [zpowsFrom] using hc
    | succ k =>
      have := ih (cur.mul I) (e + 1) (by rw [pow_succ]; exact ZI.mul_mem hc hx) k (by omega)
      simpa [zpowsFrom, show e + 1 + k = e + (k + 1) by omega] using this

def zpw (I : ZI) (n : ℕ) : List ZI := zpowsFrom I n one
def zg (L : List ZI) (k : ℕ) : ZI := L.getD k ⟨0, 0⟩

theorem zpw_mem {I : ZI} {x : ℝ} (hx : I.mem x) {n k : ℕ} (hk : k < n) : (zg (zpw I n) k).mem (x ^ k) := by
  have := zpowsFrom_mem hx n one 0 (by simpa using one_mem) k hk
  simpa [zg, zpw] using this

/-- Integer box for the six trigonometric values. -/
structure ZBox where
  ca : ZI
  sa : ZI
  cb : ZI
  sb : ZI
  cg : ZI
  sg : ZI

def ZBox.mem (B : ZBox) (a b g : ℝ) : Prop :=
  B.ca.mem (cos a) ∧ B.sa.mem (sin a) ∧ B.cb.mem (cos b) ∧ B.sb.mem (sin b) ∧
    B.cg.mem (cos g) ∧ B.sg.mem (sin g)

structure ZTab where
  ca : List ZI
  sa : List ZI
  cb : List ZI
  sb : List ZI
  cg : List ZI
  sg : List ZI

def ZBox.tab (B : ZBox) (n : ℕ) : ZTab :=
  ⟨zpw B.ca n, zpw B.sa n, zpw B.cb n, zpw B.sb n, zpw B.cg n, zpw B.sg n⟩

/-- Integer monomial: coefficient interval (scaled) and exponents. -/
structure ZMono where
  clo : ℤ
  chi : ℤ
  a1 : ℕ
  b1 : ℕ
  a2 : ℕ
  b2 : ℕ
  a3 : ℕ
  b3 : ℕ
deriving DecidableEq

def ZMono.iv (m : ZMono) (T : ZTab) : ZI :=
  (((((((⟨m.clo, m.chi⟩ : ZI).mul (zg T.ca m.a1)).mul (zg T.sa m.b1)).mul (zg T.cb m.a2)).mul
    (zg T.sb m.b2)).mul (zg T.cg m.a3)).mul (zg T.sg m.b3))

def ztiv (P : List ZMono) (T : ZTab) : ZI := P.foldr (fun m acc => (m.iv T).add acc) ⟨0, 0⟩

/-- `Z` encloses the rational monomial `m` with exponents bounded by `n`. -/
def ZMono.encl (z : ZMono) (m : Mono) (n : ℕ) : Bool :=
  decide ((z.clo : ℚ) ≤ m.c * SC) && decide (m.c * SC ≤ (z.chi : ℚ)) &&
  z.a1 == m.a1 && z.b1 == m.b1 && z.a2 == m.a2 && z.b2 == m.b2 && z.a3 == m.a3 && z.b3 == m.b3 &&
  decide (m.a1 < n) && decide (m.b1 < n) && decide (m.a2 < n) && decide (m.b2 < n) &&
  decide (m.a3 < n) && decide (m.b3 < n)

def enclAll (Z : List ZMono) (P : List Mono) (n : ℕ) : Bool :=
  Z.length == P.length && (List.zip Z P).all (fun x => x.1.encl x.2 n)

theorem ZMono.iv_mem {z : ZMono} {m : Mono} {n : ℕ} (he : z.encl m n = true) {B : ZBox} {a b g : ℝ}
    (hB : B.mem a b g) : (z.iv (B.tab n)).mem (m.ev a b g) := by
  simp only [ZMono.encl, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, n1⟩, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩ := he
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  have hc : (⟨z.clo, z.chi⟩ : ZI).mem (m.c : ℝ) := by
    have a : ((z.clo : ℚ) : ℝ) ≤ ((m.c * SC : ℚ) : ℝ) := by exact_mod_cast hc1
    have b : ((m.c * SC : ℚ) : ℝ) ≤ ((z.chi : ℚ) : ℝ) := by exact_mod_cast hc2
    push_cast at a b; exact ⟨a, b⟩
  have e : m.ev a b g = ((((((m.c : ℝ) * cos a ^ m.a1) * sin a ^ m.b1) * cos b ^ m.a2) * sin b ^ m.b2) *
      cos g ^ m.a3) * sin g ^ m.b3 := by simp only [Mono.ev]; ring
  rw [e]
  simp only [ZMono.iv, ZBox.tab, e1, e2, e3, e4, e5, e6]
  exact ZI.mul_mem (ZI.mul_mem (ZI.mul_mem (ZI.mul_mem (ZI.mul_mem (ZI.mul_mem hc
    (zpw_mem h1 n1)) (zpw_mem h2 n2)) (zpw_mem h3 n3)) (zpw_mem h4 n4)) (zpw_mem h5 n5)) (zpw_mem h6 n6)

theorem ztiv_mem {Z : List ZMono} {P : List Mono} {n : ℕ} (he : enclAll Z P n = true) {B : ZBox} {a b g : ℝ}
    (hB : B.mem a b g) : (ztiv Z (B.tab n)).mem (tev P a b g) := by
  simp only [enclAll, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he
  obtain ⟨hlen, hall⟩ := he
  induction Z generalizing P with
  | nil =>
    cases P with
    | nil => simp [ztiv, tev, ZI.mem]
    | cons _ _ => simp at hlen
  | cons z Z ih =>
    cases P with
    | nil => simp at hlen
    | cons m P =>
      simp only [List.length_cons, add_left_inj] at hlen
      simp only [ztiv, List.foldr_cons, tev, List.map_cons, List.sum_cons] at ih ⊢
      refine ZI.add_mem (ZMono.iv_mem (hall (z, m) (by simp)) hB) ?_
      exact ih hlen (fun x hx => hall x (by simp [hx]))

end Thomson.AngleCert

/-! ## Degree-8 angle certificate, integer version -/

namespace Thomson.AngleCert
open Real Set

deriving instance DecidableEq for Mono

structure ZCS where
  c : ZI
  s : ZI
deriving DecidableEq

def ZCS.mem (x : ZCS) (θ : ℝ) : Prop := x.c.mem (cos θ) ∧ x.s.mem (sin θ)

def dLo : ℚ := 3141592 / 1000000 / 180
def dHi : ℚ := 3141593 / 1000000 / 180

theorem pi_lo' : ((3141592 / 1000000 : ℚ) : ℝ) < π := by
  have := Real.pi_gt_d6; push_cast; norm_num at this ⊢; linarith
theorem pi_hi' : π < ((3141593 / 1000000 : ℚ) : ℝ) := by
  have := Real.pi_lt_d6; push_cast; norm_num at this ⊢; linarith

theorem delta_bounds : ((dLo : ℚ) : ℝ) ≤ π / 180 ∧ π / 180 ≤ ((dHi : ℚ) : ℝ) := by
  have h1 := pi_lo'; have h2 := pi_hi'
  simp only [dLo, dHi] at *; push_cast at *; constructor <;> linarith

def qD : ℚ × ℚ := (1 - dHi ^ 2 / 2 - dHi ^ 4 * 5 / 96, 1 - dLo ^ 2 / 2 + dHi ^ 4 * 5 / 96)
def qS : ℚ × ℚ := (dLo - dHi ^ 3 / 6 - dHi ^ 4 * 5 / 96, dHi - dLo ^ 3 / 6 + dHi ^ 4 * 5 / 96)

theorem cos_delta : ((qD.1 : ℚ) : ℝ) ≤ cos (π / 180) ∧ cos (π / 180) ≤ ((qD.2 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := delta_bounds
  set x := π / 180 with hx
  have hd0 : (0:ℝ) ≤ (dLo : ℝ) := by simp [dLo]; norm_num
  have hx0 : 0 ≤ x := le_trans hd0 h1
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]; refine le_trans h2 ?_; simp [dHi]; norm_num
  have hb := Real.cos_bound hx1
  rw [abs_of_nonneg hx0] at hb
  have hx2l : (dLo:ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hd0 h1 2
  have hx2h : x ^ 2 ≤ (dHi:ℝ) ^ 2 := pow_le_pow_left₀ hx0 h2 2
  have hx4h : x ^ 4 ≤ (dHi:ℝ) ^ 4 := pow_le_pow_left₀ hx0 h2 4
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  simp only [qD]; push_cast
  constructor <;> nlinarith

theorem sin_delta : ((qS.1 : ℚ) : ℝ) ≤ sin (π / 180) ∧ sin (π / 180) ≤ ((qS.2 : ℚ) : ℝ) := by
  obtain ⟨h1, h2⟩ := delta_bounds
  set x := π / 180 with hx
  have hd0 : (0:ℝ) ≤ (dLo : ℝ) := by simp [dLo]; norm_num
  have hx0 : 0 ≤ x := le_trans hd0 h1
  have hx1 : |x| ≤ 1 := by
    rw [abs_of_nonneg hx0]; refine le_trans h2 ?_; simp [dHi]; norm_num
  have hb := Real.sin_bound hx1
  rw [abs_of_nonneg hx0] at hb
  have hx3l : (dLo:ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hd0 h1 3
  have hx3h : x ^ 3 ≤ (dHi:ℝ) ^ 3 := pow_le_pow_left₀ hx0 h2 3
  have hx4h : x ^ 4 ≤ (dHi:ℝ) ^ 4 := pow_le_pow_left₀ hx0 h2 4
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  simp only [qS]; push_cast
  constructor <;> nlinarith

/-- Integer interval from rational bounds. -/
def ofQ (lo hi : ℚ) : ZI := ⟨⌊lo * SC⌋, ⌈hi * SC⌉⟩

theorem ofQ_mem {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) : (ofQ lo hi).mem x := by
  have hS := SC_pos
  have f1 : ((⌊lo * SC⌋ : ℤ) : ℝ) ≤ ((lo * SC : ℚ) : ℝ) := by exact_mod_cast Int.floor_le _
  have f2 : ((hi * SC : ℚ) : ℝ) ≤ ((⌈hi * SC⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil _
  push_cast at f1 f2
  exact ⟨f1.trans (by nlinarith), le_trans (by nlinarith) f2⟩

def cosD : ZI := ofQ qD.1 qD.2
def sinD : ZI := ofQ qS.1 qS.2

theorem cosD_mem : cosD.mem (cos (π / 180)) := ofQ_mem cos_delta.1 cos_delta.2
theorem sinD_mem : sinD.mem (sin (π / 180)) := ofQ_mem sin_delta.1 sin_delta.2

def stepUp (x : ZCS) : ZCS :=
  ⟨(x.c.mul cosD).add (x.s.mul sinD).neg, (x.s.mul cosD).add (x.c.mul sinD)⟩
def stepDn (x : ZCS) : ZCS :=
  ⟨(x.c.mul cosD).add (x.s.mul sinD), (x.s.mul cosD).add (x.c.mul sinD).neg⟩

theorem stepUp_mem {x : ZCS} {θ : ℝ} (h : x.mem θ) : (stepUp x).mem (θ + π / 180) := by
  obtain ⟨hc, hs⟩ := h
  constructor
  · rw [Real.cos_add, sub_eq_add_neg]
    exact ZI.add_mem (ZI.mul_mem hc cosD_mem) (ZI.neg_mem (ZI.mul_mem hs sinD_mem))
  · rw [Real.sin_add]
    exact ZI.add_mem (ZI.mul_mem hs cosD_mem) (ZI.mul_mem hc sinD_mem)

theorem stepDn_mem {x : ZCS} {θ : ℝ} (h : x.mem θ) : (stepDn x).mem (θ - π / 180) := by
  obtain ⟨hc, hs⟩ := h
  constructor
  · rw [Real.cos_sub]
    exact ZI.add_mem (ZI.mul_mem hc cosD_mem) (ZI.mul_mem hs sinD_mem)
  · rw [Real.sin_sub, sub_eq_add_neg]
    exact ZI.add_mem (ZI.mul_mem hs cosD_mem) (ZI.neg_mem (ZI.mul_mem hc sinD_mem))

def ztbList : List ZCS := [
  ⟨⟨18446707036993619846, 18446768273957403904⟩, ⟨-29874868794193, 32528841642656⟩⟩,
  ⟨⟨18443898178828504360, 18443958173936669723⟩, ⟨321910735265006669, 321971817319319430⟩⟩,
  ⟨⟨18435471113068662866, 18435529884067192111⟩, ⟨643753272389453454, 643813050938982340⟩⟩,
  ⟨⟨18421428406949011847, 18421485971331331933⟩, ⟨965399700463938415, 965458193444849929⟩⟩,
  ⟨⟨18401774338277588328, 18401830713289647482⟩, ⟨1286752043178485905, 1286809268316951358⟩⟩,
  ⟨⟨18376514894132591991, 18376570096777830890⟩, ⟨1607712413798371780, 1607768388615632934⟩⟩,
  ⟨⟨18345657769038765572, 18345711816082984318⟩, ⟨1928183044981456007, 1928237786798779371⟩⟩,
  ⟨⟨18309212362623669063, 18309265270599791413⟩, ⟨2248066318559145851, 2248119844502667157⟩⟩,
  ⟨⟨18267189776754561641, 18267241561967297954⟩, ⟨2567264795271918100, 2567317122277378463⟩⟩,
  ⟨⟨18219602812156763504, 18219653490687173825⟩, ⟨2885681244450342624, 2885732389267717873⟩⟩,
  ⟨⟨18166465964514527700, 18166515552224486396⟩, ⟨3203218673632566160, 3203268652830590812⟩⟩,
  ⟨⟨18107795420055609681, 18107843932592173025⟩, ⟨3519780358109234588, 3519829188079821924⟩⟩,
  ⟨⟨18043609050620879595, 18043656503420557665⟩, ⟨3835269870386854037, 3835317567349413718⟩⟩,
  ⟨⟨17973926408220479169, 17973972816513413416⟩, ⟨4149591109560616026, 4149637689566270681⟩⟩,
  ⟨⟨17898768719078181455, 17898814097892229286⟩, ⟨4462648330587739417, 4462693809523441610⟩⟩,
  ⟨⟨17818158877165767602, 17818203241330495287⟩, ⟨4774346173452412259, 4774390567044963238⟩⟩,
  ⟨⟨17732121437229390166, 17732164801379975377⟩, ⟨5084589692213449608, 5084633016033421221⟩⟩,
  ⟨⟨17640682607310047207, 17640724985891092473⟩, ⟨5393284383925819173, 5393326653391380317⟩⟩,
  ⟨⟨17543870240760445538, 17543911648029703885⟩, ⟨5700336217427225002, 5700377447807873970⟩⟩,
  ⟨⟨17441713827760684873, 17441754277792698900⟩, ⟨6005651661980980576, 6005691868401184647⟩⟩,
  ⟨⟨17334244486335347300, 17334283993025002929⟩, ⟨6309137715766446427, 6309176913209190032⟩⟩,
  ⟨⟨17221494952874728382, 17221533529940724505⟩, ⟨6610701934208353840, 6610740137518596622⟩⟩,
  ⟨⟨17103499572163097220, 17103537233151332439⟩, ⟨6910252458136385263, 6910289682024431351⟩⟩,
  ⟨⟨16980294286917022981, 16980331045203900649⟩, ⟨7207698041766433777, 7207734300811213558⟩⟩,
  ⟨⟨16851916626836954647, 16851952495632607371⟩, ⟨7502948080495018265, 7502983389147283959⟩⟩,
  ⟨⟨16718405697175388986, 16718440689526823756⟩, ⟨7795912638498387865, 7795947011083824164⟩⟩,
  ⟨⟨16579802166825108995, 16579836295619274096⟩, ⟨8086502476127908756, 8086535926850159807⟩⟩,
  ⟨⟨16436148255931121295, 16436181533897896125⟩, ⟨8374629077093388409, 8374661620037002385⟩⟩,
  ⟨⟨16287487723030065998, 16287520162745174912⟩, ⟨8660204675426056999, 8660236324559349512⟩⟩,
  ⟨⟨16133865851721016516, 16133897465608867815⟩, ⟨8943142282212992825, 8943173051390830414⟩⟩,
  ⟨⟨15975329436871729550, 15975360237208180693⟩, ⟨9223355712094848175, 9223385615061353096⟩⟩,
  ⟨⟨15811926770364546960, 15811956769279597089⟩, ⟨9500759609518804197, 9500788659909981735⟩⟩,
  ⟨⟨15643707626386291483, 15643736835866702327⟩, ⟨9775269474738757885, 9775297686085047393⟩⟩,
  ⟨⟨15470723246266637140, 15470751678158483355⟩, ⟨10046801689554821280, 10046829075283572144⟩⟩,
  ⟨⟨15293026322869572738, 15293053988880722720⟩, ⟨10315273542784292409, 10315300116222166137⟩⟩,
  ⟨⟨15110670984542712972, 15110697896245241184⟩, ⟨10580603255456339261, 10580629029831638870⟩⟩,
  ⟨⟨14923712778629346355, 14923738947461878180⟩, ⟨10842710005722722282, 10842734994167650162⟩⟩,
  ⟨⟨14732208654548242363, 14732234091818232498⟩, ⟨11101513953476967342, 11101538169029812762⟩⟩,
  ⟨⟨14536216946446371872, 14536241663332317251⟩, ⟨11356936264674489955, 11356959720281747371⟩⟩,
  ⟨⟨14335797355429825040, 14335821362983413282⟩, ⟨11608899135346262619, 11608921843864681935⟩⟩,
  ⟨⟨14131010931378339284, 14131034240526533632⟩, ⟨11857325815298710494, 11857347789497280417⟩⟩,
  ⟨⟨13921920054348976839, 13921942675896038559⟩, ⟨12102140631492616205, 12102161884054481829⟩⟩,
  ⟨⟨13708588415574616516, 13708610360204065710⟩, ⟨12343269011093912349, 12343289554618228110⟩⟩,
  ⟨⟨13491080998063047734, 13491102276339563501⟩, ⟨12580637504189340222, 12580657351193059326⟩⟩,
  ⟨⟨13269464056802576518, 13269484679173837410⟩, ⟨12814173806160055361, 12814192969079656817⟩⟩,
  ⟨⟨13043805098580173057, 13043825075378638745⟩, ⟨13043806779706364700, 13043825270899519058⟩⟩,
  ⟨⟨12814172861418308411, 12814192202862943466⟩, ⟨13269466476516886403, 13269484308264061306⟩⟩,
  ⟨⟨12580637293636744113, 12580656009834684820⟩, ⟨13491084158575531742, 13491101343081538380⟩⟩,
  ⟨⟨12343269532545652669, 12343287633493817754⟩, ⟨13708592319099818726, 13708608868495300291⟩⟩,
  ⟨⟨12102141882776559232, 12102159378363205393⟩, ⟨13921924703104139469, 13921940629447002685⟩⟩,
  ⟨⟨11857327794257705081, 11857344694263928196⟩, ⟨14131016327581717540, 14131031642858508356⟩⟩,
  ⟨⟨11608901839840541820, 11608918153941724695⟩, ⟨14335803501299107683, 14335818217426332190⟩⟩,
  ⟨⟨11356939692584171502, 11356955430351379014⟩, ⟨14536223844197208321, 14536237973022599971⟩⟩,
  ⟨⟨11101518102704652061, 11101533273605974545⟩, ⟨14732216306392877116, 14732229859696611293⟩⟩,
  ⟨⟨10842714874196189523, 10842729487598035241⟩, ⟨14923721186775361512, 14923734176271218519⟩⟩,
  ⟨⟨10580608841131338429, 10580622906299675946⟩, ⟨15110680151191879625, 15110692588528357128⟩⟩,
  ⟨⟨10315279843647429655, 10315293369748980949⟩, ⟨15293036250216811975, 15293048146978187956⟩⟩,
  ⟨⟨10046808703626540407, 10046821699729925517⟩, ⟨15470733936499091404, 15470745304206438658⟩⟩,
  ⟨⟨9775277200076414524, 9775289675153248545⟩, ⟨15643719081682507003, 15643729931794660217⟩⟩,
  ⟨⟨9500768044219832296, 9500780007145775512⟩, ⟨15811938992893767970, 15811949336808244405⟩⟩,
  ⟨⟨9223364854300017832, 9223376313855779778⟩, ⟨15975342428793304973, 15975352277847179782⟩⟩,
  ⟨⟨8943152130109758504, 8943163094982056729⟩, ⟨16133879615183919804, 16133888980654656999⟩⟩,
  ⟨⟨8660215227251995150, 8660225706034469453⟩, ⟨16287502260172528776, 16287511153278768864⟩⟩,
  ⟨⟨8374640331139723515, 8374650332333806419⟩, ⟨16436163568880381466, 16436172000782686758⟩⟩,
  ⟨⟨8086514430743126821, 8086523962758871039⟩, ⟨16579818257697273923, 16579826239498832522⟩⟩,
  ⟨⟨7795925292091936357, 7795934363248799992⟩, ⟨16718422568075414383, 16718430110822703852⟩⟩,
  ⟨⟨7502961431541091530, 7502970050068681747⟩, ⟨16851934279858739745, 16851941394542151451⟩⟩,
  ⟨⟨7207712088807842921, 7207720262846618825⟩, ⟨16980312724143622578, 16980319421698047706⟩⟩,
  ⟨⟨6910267199788511516, 6910274937390446957⟩, ⟨17103518795667051171, 17103525086972429387⟩⟩,
  ⟨⟨6610717369163184404, 6610724678292391425⟩, ⟨17221514964718509062, 17221520860600340811⟩⟩,
  ⟨⟨6309153842796691812, 6309160731330005442⟩, ⟨17334265288571925585, 17334270799801749006⟩⟩,
  ⟨⟨6005668479944272425, 6005674955671797521⟩, ⟨17441735422434215152, 17441740559730048573⟩⟩,
  ⟨⟨5700353725270393416, 5700359795896014246⟩, ⟨17543892629907070242, 17543897403933821237⟩⟩,
  ⟨⟨5393302580689248531, 5393308253831101786⟩, ⟨17640705792958821341, 17640710214328663302⟩⟩,
  ⟨⟨5084608577035511905, 5084613860226423801⟩, ⟨17732145421403326308, 17732149500676043500⟩⟩,
  ⟨⟨4774365745573976957, 4774370646261865121⟩, ⟨17818183661883001811, 17818187409566303864⟩⟩,
  ⟨⟨4462668589356758833, 4462673114904999613⟩, ⟨17898794306353260518, 17898797732903067304⟩⟩,
  ⟨⟨4149612054436785265, 4149616212124547129⟩, ⟨17973952800065769601, 17973955915886467450⟩⟩,
  ⟨⟨3835291500946344509, 3835295297968888179⟩, ⟨18043636249048098783, 18043639064492768976⟩⟩,
  ⟨⟨3519802674049500112, 3519806117518446078⟩, ⟨18107823427077479549, 18107825952448100035⟩⟩,
  ⟨⟨3203241674777220710, 3203244771720784741⟩, ⟨18166494782146551263, 18166497027694172525⟩⟩,
  ⟨⟨2885704930754108747, 2885707688117306042⟩, ⟨18219632442419124645, 18219634418344020657⟩⟩,
  ⟨⟨2567289166825645055, 2567291591470463643⟩, ⟨18267220221674148449, 18267221938125943638⟩⟩,
  ⟨⟨2248091375594896525, 2248093474300440521⟩, ⟨18309243624236221037, 18309245091313994189⟩⟩,
  ⟨⟨1928208787877661677, 1928210567340265006⟩, ⟨18345689849391144987, 18345691077143511000⟩⟩,
  ⟨⟨1607738843085053788, 1607740309918364968⟩, ⟨18376547795285179705, 18376548793710350113⟩⟩,
  ⟨⟨1286779159542543335, 1286780320277581908⟩, ⟨18401808062306804294, 18401808841352627473⟩⟩,
  ⟨⟨965427504754500872, 965428365839686065⟩, ⟨18421462955949960570, 18421463525513942527⟩⟩,
  ⟨⟨643781765623298044, 643782333424450232⟩, ⟨18435506489157904047, 18435506859087210696⟩⟩,
  ⟨⟨321939918632038311, 321940199432353851⟩, ⟨18443934384146948934, 18443934564238390759⟩⟩,
  ⟨⟨0, 0⟩, ⟨18446744073709551616, 18446744073709551616⟩⟩,
  ⟨⟨-321940199432353851, -321939918632038311⟩, ⟨18443934384146948934, 18443934564238390759⟩⟩,
  ⟨⟨-643782333424450232, -643781765623298044⟩, ⟨18435506489157904047, 18435506859087210696⟩⟩,
  ⟨⟨-965428365839686065, -965427504754500872⟩, ⟨18421462955949960570, 18421463525513942527⟩⟩,
  ⟨⟨-1286780320277581908, -1286779159542543335⟩, ⟨18401808062306804294, 18401808841352627473⟩⟩,
  ⟨⟨-1607740309918364968, -1607738843085053788⟩, ⟨18376547795285179705, 18376548793710350113⟩⟩,
  ⟨⟨-1928210567340265006, -1928208787877661677⟩, ⟨18345689849391144987, 18345691077143511000⟩⟩,
  ⟨⟨-2248093474300440521, -2248091375594896525⟩, ⟨18309243624236221037, 18309245091313994189⟩⟩,
  ⟨⟨-2567291591470463643, -2567289166825645055⟩, ⟨18267220221674148449, 18267221938125943638⟩⟩,
  ⟨⟨-2885707688117306042, -2885704930754108747⟩, ⟨18219632442419124645, 18219634418344020657⟩⟩,
  ⟨⟨-3203244771720784741, -3203241674777220710⟩, ⟨18166494782146551263, 18166497027694172525⟩⟩,
  ⟨⟨-3519806117518446078, -3519802674049500112⟩, ⟨18107823427077479549, 18107825952448100035⟩⟩,
  ⟨⟨-3835295297968888179, -3835291500946344509⟩, ⟨18043636249048098783, 18043639064492768976⟩⟩,
  ⟨⟨-4149616212124547129, -4149612054436785265⟩, ⟨17973952800065769601, 17973955915886467450⟩⟩,
  ⟨⟨-4462673114904999613, -4462668589356758833⟩, ⟨17898794306353260518, 17898797732903067304⟩⟩,
  ⟨⟨-4774370646261865121, -4774365745573976957⟩, ⟨17818183661883001811, 17818187409566303864⟩⟩,
  ⟨⟨-5084613860226423801, -5084608577035511905⟩, ⟨17732145421403326308, 17732149500676043500⟩⟩,
  ⟨⟨-5393308253831101786, -5393302580689248531⟩, ⟨17640705792958821341, 17640710214328663302⟩⟩,
  ⟨⟨-5700359795896014246, -5700353725270393416⟩, ⟨17543892629907070242, 17543897403933821237⟩⟩,
  ⟨⟨-6005674955671797521, -6005668479944272425⟩, ⟨17441735422434215152, 17441740559730048573⟩⟩,
  ⟨⟨-6309160731330005442, -6309153842796691812⟩, ⟨17334265288571925585, 17334270799801749006⟩⟩,
  ⟨⟨-6610724678292391425, -6610717369163184404⟩, ⟨17221514964718509062, 17221520860600340811⟩⟩,
  ⟨⟨-6910274937390446957, -6910267199788511516⟩, ⟨17103518795667051171, 17103525086972429387⟩⟩,
  ⟨⟨-7207720262846618825, -7207712088807842921⟩, ⟨16980312724143622578, 16980319421698047706⟩⟩,
  ⟨⟨-7502970050068681747, -7502961431541091530⟩, ⟨16851934279858739745, 16851941394542151451⟩⟩,
  ⟨⟨-7795934363248799992, -7795925292091936357⟩, ⟨16718422568075414383, 16718430110822703852⟩⟩,
  ⟨⟨-8086523962758871039, -8086514430743126821⟩, ⟨16579818257697273923, 16579826239498832522⟩⟩,
  ⟨⟨-8374650332333806419, -8374640331139723515⟩, ⟨16436163568880381466, 16436172000782686758⟩⟩,
  ⟨⟨-8660225706034469453, -8660215227251995150⟩, ⟨16287502260172528776, 16287511153278768864⟩⟩,
  ⟨⟨-8943163094982056729, -8943152130109758504⟩, ⟨16133879615183919804, 16133888980654656999⟩⟩,
  ⟨⟨-9223376313855779778, -9223364854300017832⟩, ⟨15975342428793304973, 15975352277847179782⟩⟩,
  ⟨⟨-9500780007145775512, -9500768044219832296⟩, ⟨15811938992893767970, 15811949336808244405⟩⟩,
  ⟨⟨-9775289675153248545, -9775277200076414524⟩, ⟨15643719081682507003, 15643729931794660217⟩⟩,
  ⟨⟨-10046821699729925517, -10046808703626540407⟩, ⟨15470733936499091404, 15470745304206438658⟩⟩,
  ⟨⟨-10315293369748980949, -10315279843647429655⟩, ⟨15293036250216811975, 15293048146978187956⟩⟩,
  ⟨⟨-10580622906299675946, -10580608841131338429⟩, ⟨15110680151191879625, 15110692588528357128⟩⟩,
  ⟨⟨-10842729487598035241, -10842714874196189523⟩, ⟨14923721186775361512, 14923734176271218519⟩⟩,
  ⟨⟨-11101533273605974545, -11101518102704652061⟩, ⟨14732216306392877116, 14732229859696611293⟩⟩,
  ⟨⟨-11356955430351379014, -11356939692584171502⟩, ⟨14536223844197208321, 14536237973022599971⟩⟩,
  ⟨⟨-11608918153941724695, -11608901839840541820⟩, ⟨14335803501299107683, 14335818217426332190⟩⟩,
  ⟨⟨-11857344694263928196, -11857327794257705081⟩, ⟨14131016327581717540, 14131031642858508356⟩⟩,
  ⟨⟨-12102159378363205393, -12102141882776559232⟩, ⟨13921924703104139469, 13921940629447002685⟩⟩,
  ⟨⟨-12343287633493817754, -12343269532545652669⟩, ⟨13708592319099818726, 13708608868495300291⟩⟩,
  ⟨⟨-12580656009834684820, -12580637293636744113⟩, ⟨13491084158575531742, 13491101343081538380⟩⟩,
  ⟨⟨-12814192202862943466, -12814172861418308411⟩, ⟨13269466476516886403, 13269484308264061306⟩⟩,
  ⟨⟨-13043825075378638745, -13043805098580173057⟩, ⟨13043806779706364700, 13043825270899519058⟩⟩,
  ⟨⟨-13269484679173837410, -13269464056802576518⟩, ⟨12814173806160055361, 12814192969079656817⟩⟩,
  ⟨⟨-13491102276339563501, -13491080998063047734⟩, ⟨12580637504189340222, 12580657351193059326⟩⟩,
  ⟨⟨-13708610360204065710, -13708588415574616516⟩, ⟨12343269011093912349, 12343289554618228110⟩⟩,
  ⟨⟨-13921942675896038559, -13921920054348976839⟩, ⟨12102140631492616205, 12102161884054481829⟩⟩,
  ⟨⟨-14131034240526533632, -14131010931378339284⟩, ⟨11857325815298710494, 11857347789497280417⟩⟩,
  ⟨⟨-14335821362983413282, -14335797355429825040⟩, ⟨11608899135346262619, 11608921843864681935⟩⟩,
  ⟨⟨-14536241663332317251, -14536216946446371872⟩, ⟨11356936264674489955, 11356959720281747371⟩⟩,
  ⟨⟨-14732234091818232498, -14732208654548242363⟩, ⟨11101513953476967342, 11101538169029812762⟩⟩,
  ⟨⟨-14923738947461878180, -14923712778629346355⟩, ⟨10842710005722722282, 10842734994167650162⟩⟩,
  ⟨⟨-15110697896245241184, -15110670984542712972⟩, ⟨10580603255456339261, 10580629029831638870⟩⟩,
  ⟨⟨-15293053988880722720, -15293026322869572738⟩, ⟨10315273542784292409, 10315300116222166137⟩⟩,
  ⟨⟨-15470751678158483355, -15470723246266637140⟩, ⟨10046801689554821280, 10046829075283572144⟩⟩,
  ⟨⟨-15643736835866702327, -15643707626386291483⟩, ⟨9775269474738757885, 9775297686085047393⟩⟩,
  ⟨⟨-15811956769279597089, -15811926770364546960⟩, ⟨9500759609518804197, 9500788659909981735⟩⟩,
  ⟨⟨-15975360237208180693, -15975329436871729550⟩, ⟨9223355712094848175, 9223385615061353096⟩⟩,
  ⟨⟨-16133897465608867815, -16133865851721016516⟩, ⟨8943142282212992825, 8943173051390830414⟩⟩,
  ⟨⟨-16287520162745174912, -16287487723030065998⟩, ⟨8660204675426056999, 8660236324559349512⟩⟩,
  ⟨⟨-16436181533897896125, -16436148255931121295⟩, ⟨8374629077093388409, 8374661620037002385⟩⟩,
  ⟨⟨-16579836295619274096, -16579802166825108995⟩, ⟨8086502476127908756, 8086535926850159807⟩⟩,
  ⟨⟨-16718440689526823756, -16718405697175388986⟩, ⟨7795912638498387865, 7795947011083824164⟩⟩,
  ⟨⟨-16851952495632607371, -16851916626836954647⟩, ⟨7502948080495018265, 7502983389147283959⟩⟩,
  ⟨⟨-16980331045203900649, -16980294286917022981⟩, ⟨7207698041766433777, 7207734300811213558⟩⟩,
  ⟨⟨-17103537233151332439, -17103499572163097220⟩, ⟨6910252458136385263, 6910289682024431351⟩⟩,
  ⟨⟨-17221533529940724505, -17221494952874728382⟩, ⟨6610701934208353840, 6610740137518596622⟩⟩,
  ⟨⟨-17334283993025002929, -17334244486335347300⟩, ⟨6309137715766446427, 6309176913209190032⟩⟩,
  ⟨⟨-17441754277792698900, -17441713827760684873⟩, ⟨6005651661980980576, 6005691868401184647⟩⟩,
  ⟨⟨-17543911648029703885, -17543870240760445538⟩, ⟨5700336217427225002, 5700377447807873970⟩⟩,
  ⟨⟨-17640724985891092473, -17640682607310047207⟩, ⟨5393284383925819173, 5393326653391380317⟩⟩,
  ⟨⟨-17732164801379975377, -17732121437229390166⟩, ⟨5084589692213449608, 5084633016033421221⟩⟩,
  ⟨⟨-17818203241330495287, -17818158877165767602⟩, ⟨4774346173452412259, 4774390567044963238⟩⟩,
  ⟨⟨-17898814097892229286, -17898768719078181455⟩, ⟨4462648330587739417, 4462693809523441610⟩⟩,
  ⟨⟨-17973972816513413416, -17973926408220479169⟩, ⟨4149591109560616026, 4149637689566270681⟩⟩,
  ⟨⟨-18043656503420557665, -18043609050620879595⟩, ⟨3835269870386854037, 3835317567349413718⟩⟩,
  ⟨⟨-18107843932592173025, -18107795420055609681⟩, ⟨3519780358109234588, 3519829188079821924⟩⟩,
  ⟨⟨-18166515552224486396, -18166465964514527700⟩, ⟨3203218673632566160, 3203268652830590812⟩⟩,
  ⟨⟨-18219653490687173825, -18219602812156763504⟩, ⟨2885681244450342624, 2885732389267717873⟩⟩,
  ⟨⟨-18267241561967297954, -18267189776754561641⟩, ⟨2567264795271918100, 2567317122277378463⟩⟩,
  ⟨⟨-18309265270599791413, -18309212362623669063⟩, ⟨2248066318559145851, 2248119844502667157⟩⟩,
  ⟨⟨-18345711816082984318, -18345657769038765572⟩, ⟨1928183044981456007, 1928237786798779371⟩⟩,
  ⟨⟨-18376570096777830890, -18376514894132591991⟩, ⟨1607712413798371780, 1607768388615632934⟩⟩,
  ⟨⟨-18401830713289647482, -18401774338277588328⟩, ⟨1286752043178485905, 1286809268316951358⟩⟩,
  ⟨⟨-18421485971331331933, -18421428406949011847⟩, ⟨965399700463938415, 965458193444849929⟩⟩,
  ⟨⟨-18435529884067192111, -18435471113068662866⟩, ⟨643753272389453454, 643813050938982340⟩⟩,
  ⟨⟨-18443958173936669723, -18443898178828504360⟩, ⟨321910735265006669, 321971817319319430⟩⟩,
  ⟨⟨-18446768273957403904, -18446707036993619846⟩, ⟨-29874868794193, 32528841642656⟩⟩
]


def tb (m : ℕ) : ZCS := ztbList.getD m ⟨⟨0, 0⟩, ⟨0, 0⟩⟩

theorem tb90 : tb 90 = ⟨⟨0, 0⟩, ⟨SC, SC⟩⟩ := by decide +kernel
theorem tbUp : ∀ n, n < 90 → stepUp (tb (90 + n)) = tb (91 + n) := by decide +kernel
theorem tbDn : ∀ n, n < 90 → stepDn (tb (90 - n)) = tb (89 - n) := by decide +kernel

theorem tb_mem (m : ℕ) (hm : m ≤ 180) : (tb m).mem ((m : ℝ) * π / 180) := by
  have base : (tb 90).mem ((90 : ℕ) * π / 180) := by
    have e : ((90 : ℕ) : ℝ) * π / 180 = π / 2 := by push_cast; ring
    rw [tb90, e]
    exact ⟨by rw [Real.cos_pi_div_two]; simp [ZI.mem], by rw [Real.sin_pi_div_two]; simp [ZI.mem]⟩
  rcases le_total 90 m with h | h
  · obtain ⟨n, rfl⟩ : ∃ n, m = 90 + n := ⟨m - 90, by omega⟩
    have hn : n ≤ 90 := by omega
    clear hm h
    induction n with
    | zero => simpa using base
    | succ n ih =>
      have hs := stepUp_mem (ih (by omega))
      rw [tbUp n (by omega)] at hs
      have e : ((90 + n : ℕ) : ℝ) * π / 180 + π / 180 = ((90 + (n + 1) : ℕ) : ℝ) * π / 180 := by
        push_cast; ring
      rw [e, show 91 + n = 90 + (n + 1) by omega] at hs
      exact hs
  · obtain ⟨n, hn, rfl⟩ : ∃ n, n ≤ 90 ∧ m = 90 - n := ⟨90 - m, by omega, by omega⟩
    clear h hm
    induction n with
    | zero => simpa using base
    | succ n ih =>
      have hs := stepDn_mem (ih (by omega))
      rw [tbDn n (by omega)] at hs
      have e : ((90 - n : ℕ) : ℝ) * π / 180 - π / 180 = ((90 - (n + 1) : ℕ) : ℝ) * π / 180 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      rw [e, show 89 - n = 90 - (n + 1) by omega] at hs
      exact hs

noncomputable def deg (m : ℕ) : ℝ := (m : ℝ) * π / 180

theorem deg_mono {m n : ℕ} (h : m ≤ n) : deg m ≤ deg n := by
  unfold deg; have := Real.pi_pos
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith

theorem deg_nonneg (m : ℕ) : 0 ≤ deg m := by unfold deg; have := Real.pi_pos; positivity

theorem deg_le_pi {m : ℕ} (h : m ≤ 180) : deg m ≤ π := by
  unfold deg; have := Real.pi_pos
  have : (m : ℝ) ≤ 180 := by exact_mod_cast h
  rw [div_le_iff₀ (by norm_num)]; nlinarith

def cosZ (m0 m1 : ℕ) : ZI := ⟨(tb m1).c.lo, (tb m0).c.hi⟩
def sinZ (m0 m1 : ℕ) : ZI :=
  ⟨min (tb m0).s.lo (tb m1).s.lo,
   if m1 ≤ 90 then (tb m1).s.hi else if 90 ≤ m0 then (tb m0).s.hi else SC⟩

theorem cosZ_mem {m0 m1 : ℕ} (h01 : m0 ≤ m1) (h1 : m1 ≤ 180) {x : ℝ} (hx : x ∈ Icc (deg m0) (deg m1)) :
    (cosZ m0 m1).mem (cos x) := by
  have hS := SC_pos
  have t0 := (tb_mem m0 (by omega)).1
  have t1 := (tb_mem m1 h1).1
  have c1 : cos (deg m1) ≤ cos x :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_trans (deg_nonneg m0) hx.1) (deg_le_pi h1) hx.2
  have c0 : cos x ≤ cos (deg m0) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (deg_nonneg m0) (le_trans hx.2 (deg_le_pi h1)) hx.1
  unfold deg at c0 c1
  exact ⟨t1.1.trans (by nlinarith), le_trans (by nlinarith) t0.2⟩

theorem sinZ_mem {m0 m1 : ℕ} (h01 : m0 ≤ m1) (h1 : m1 ≤ 180) {x : ℝ} (hx : x ∈ Icc (deg m0) (deg m1)) :
    (sinZ m0 m1).mem (sin x) := by
  have hS := SC_pos
  have t0 := (tb_mem m0 (by omega)).2
  have t1 := (tb_mem m1 h1).2
  have hpi := Real.pi_pos
  have hseg : x ∈ segment ℝ (deg m0) (deg m1) := by rw [segment_eq_Icc (deg_mono h01)]; exact hx
  have hm0 : deg m0 ∈ Icc 0 π := ⟨deg_nonneg _, deg_le_pi (by omega)⟩
  have hm1 : deg m1 ∈ Icc 0 π := ⟨deg_nonneg _, deg_le_pi h1⟩
  have low := strictConcaveOn_sin_Icc.concaveOn.ge_on_segment hm0 hm1 hseg
  unfold deg at low t0 t1 hx
  constructor
  · simp only [sinZ, Int.cast_min]
    rcases min_choice (sin ((m0:ℝ) * π / 180)) (sin ((m1:ℝ) * π / 180)) with hmn | hmn <;>
    · rw [hmn] at low
      have := min_le_left ((tb m0).s.lo : ℝ) ((tb m1).s.lo : ℝ)
      have := min_le_right ((tb m0).s.lo : ℝ) ((tb m1).s.lo : ℝ)
      nlinarith [t0.1, t1.1]
  · simp only [sinZ]
    split_ifs with ha hb
    · have : (m1:ℝ) * π / 180 ≤ π / 2 := by
        have : (m1 : ℝ) ≤ 90 := by exact_mod_cast ha
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.1, show (0:ℝ) ≤ (m0:ℝ) * π / 180 by positivity]) this hx.2
      nlinarith [t1.2]
    · have hb' : π / 2 ≤ (m0:ℝ) * π / 180 := by
        have : (90 : ℝ) ≤ m0 := by exact_mod_cast hb
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      have hm1' : (m1:ℝ) * π / 180 ≤ π := by
        have : (m1 : ℝ) ≤ 180 := by exact_mod_cast h1
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      have e1 : sin x = sin (π - x) := (Real.sin_pi_sub x).symm
      have e2 : sin ((m0:ℝ) * π / 180) = sin (π - (m0:ℝ) * π / 180) := (Real.sin_pi_sub _).symm
      have hle : sin (π - x) ≤ sin (π - (m0:ℝ) * π / 180) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hx.2]) (by linarith) (by linarith [hx.1])
      rw [e1]; rw [← e2] at hle; nlinarith [t0.2]
    · simp only [SC]; push_cast; nlinarith [Real.sin_le_one x]

/-! ### Cells -/

def cellBoxZ (i j k : ℕ) : ZBox :=
  ⟨cosZ (55 + 3 * i) (58 + 3 * i), sinZ (55 + 3 * i) (58 + 3 * i),
   cosZ (55 + 3 * j) (58 + 3 * j), sinZ (55 + 3 * j) (58 + 3 * j),
   cosZ (36 + 6 * k) (42 + 6 * k), sinZ (36 + 6 * k) (42 + 6 * k)⟩

def ptBoxZ (p q r : ℕ) : ZBox := ⟨(tb p).c, (tb p).s, (tb q).c, (tb q).s, (tb r).c, (tb r).s⟩

def Pt : List Mono := [⟨1, 1, 0, 1, 0, 0, 0⟩, ⟨1, 0, 1, 0, 1, 1, 0⟩]
def ZPt : List ZMono := [⟨SC, SC, 1, 0, 1, 0, 0, 0⟩, ⟨SC, SC, 0, 1, 0, 1, 1, 0⟩]

theorem tev_Pt (a b g : ℝ) : tev Pt a b g = cos a * cos b + cos g * sin a * sin b := by
  simp [tev, Pt, Mono.ev]; ring

def Lq : ℚ := -2258 / 10000
def Mq : ℚ := 283449 / 500000
def piLoQ : ℚ := 3141592 / 1000000
def piHiQ : ℚ := 3141593 / 1000000

def gLo (r : ℕ) : ℤ := ⌊(r : ℚ) * piLoQ / 180 * SC⌋

def cornerZ (Z : List ZMono) (p q r : ℕ) : ℤ := (ztiv Z ((ptBoxZ p q r).tab 9)).hi - gLo r

def KZ (I : ZI) : ℤ := max 0 (-I.lo)

def cellOKZ (Z ZA ZB ZG : List ZMono) (hiB : ℚ) (i j k : ℕ) : Bool :=
  let T := (cellBoxZ i j k).tab 9
  let tI := ztiv ZPt T
  decide ((tI.hi : ℚ) < Lq * SC) || decide (Mq * SC < (tI.lo : ℚ)) ||
    (let a0 := 55 + 3 * i; let a1 := 58 + 3 * i; let b0 := 55 + 3 * j; let b1 := 58 + 3 * j
     let g0 := 36 + 6 * k; let g1 := 42 + 6 * k
     let V := max (max (max (cornerZ Z a0 b0 g0) (cornerZ Z a0 b0 g1))
                       (max (cornerZ Z a0 b1 g0) (cornerZ Z a0 b1 g1)))
                  (max (max (cornerZ Z a1 b0 g0) (cornerZ Z a1 b0 g1))
                       (max (cornerZ Z a1 b1 g0) (cornerZ Z a1 b1 g1)))
     let hA := 3 * piHiQ / 180
     let hG := 6 * piHiQ / 180
     decide ((V : ℚ) + (KZ (ztiv ZA T) : ℚ) * hA ^ 2 / 8 + (KZ (ztiv ZB T) : ℚ) * hA ^ 2 / 8 +
       (KZ (ztiv ZG T) : ℚ) * hG ^ 2 / 8 ≤ hiB * SC))

end Thomson.AngleCert

namespace Thomson.AngleCert
def P8 : List Mono := [
  ⟨(7070906259052835/9007199254740992 : ℚ), 0, 0, 0, 0, 0, 0⟩,
  ⟨(7070906259052835/9007199254740992 : ℚ), 0, 0, 0, 0, 0, 0⟩,
  ⟨(2660090170110683/36028797018963968 : ℚ), 0, 0, 2, 0, 0, 0⟩,
  ⟨(2660090170110683/36028797018963968 : ℚ), 2, 0, 0, 0, 0, 0⟩,
  ⟨(8497589182030877/72057594037927936 : ℚ), 0, 0, 4, 0, 0, 0⟩,
  ⟨(8497589182030877/72057594037927936 : ℚ), 4, 0, 0, 0, 0, 0⟩,
  ⟨(-6783930787739917/9007199254740992 : ℚ), 0, 0, 6, 0, 0, 0⟩,
  ⟨(-6783930787739917/9007199254740992 : ℚ), 6, 0, 0, 0, 0, 0⟩,
  ⟨(-102533367094353/281474976710656 : ℚ), 2, 0, 2, 0, 0, 0⟩,
  ⟨(-102533367094353/281474976710656 : ℚ), 2, 0, 2, 0, 0, 0⟩,
  ⟨(131336106963415/140737488355328 : ℚ), 2, 0, 4, 0, 0, 0⟩,
  ⟨(131336106963415/140737488355328 : ℚ), 4, 0, 2, 0, 0, 0⟩,
  ⟨(-8313643635279285/18014398509481984 : ℚ), 0, 1, 0, 1, 1, 0⟩,
  ⟨(-8313643635279285/18014398509481984 : ℚ), 0, 1, 0, 1, 1, 0⟩,
  ⟨(-6261983705823497/9007199254740992 : ℚ), 0, 1, 2, 1, 1, 0⟩,
  ⟨(-6261983705823497/9007199254740992 : ℚ), 2, 1, 0, 1, 1, 0⟩,
  ⟨(-3780147216484965/4503599627370496 : ℚ), 0, 1, 4, 1, 1, 0⟩,
  ⟨(-3780147216484965/4503599627370496 : ℚ), 4, 1, 0, 1, 1, 0⟩,
  ⟨(2078758452644979/144115188075855872 : ℚ), 2, 1, 2, 1, 1, 0⟩,
  ⟨(2078758452644979/144115188075855872 : ℚ), 2, 1, 2, 1, 1, 0⟩,
  ⟨(3787332234483055/1152921504606846976 : ℚ), 0, 2, 0, 2, 2, 0⟩,
  ⟨(3787332234483055/1152921504606846976 : ℚ), 0, 2, 0, 2, 2, 0⟩,
  ⟨(-2409021148492649/18014398509481984 : ℚ), 0, 2, 2, 2, 2, 0⟩,
  ⟨(-2409021148492649/18014398509481984 : ℚ), 2, 2, 0, 2, 2, 0⟩,
  ⟨(-7359946030177517/36028797018963968 : ℚ), 0, 3, 0, 3, 3, 0⟩,
  ⟨(-7359946030177517/36028797018963968 : ℚ), 0, 3, 0, 3, 3, 0⟩
]
def ZP8 : List ZMono := [
  ⟨14481216018540206080, 14481216018540206080, 0, 0, 0, 0, 0, 0⟩,
  ⟨14481216018540206080, 14481216018540206080, 0, 0, 0, 0, 0, 0⟩,
  ⟨1361966167096669696, 1361966167096669696, 0, 0, 2, 0, 0, 0⟩,
  ⟨1361966167096669696, 1361966167096669696, 2, 0, 0, 0, 0, 0⟩,
  ⟨2175382830599904512, 2175382830599904512, 0, 0, 4, 0, 0, 0⟩,
  ⟨2175382830599904512, 2175382830599904512, 4, 0, 0, 0, 0, 0⟩,
  ⟨-13893490253291350016, -13893490253291350016, 0, 0, 6, 0, 0, 0⟩,
  ⟨-13893490253291350016, -13893490253291350016, 6, 0, 0, 0, 0, 0⟩,
  ⟨-6719626745895518208, -6719626745895518208, 2, 0, 2, 0, 0, 0⟩,
  ⟨-6719626745895518208, -6719626745895518208, 2, 0, 2, 0, 0, 0⟩,
  ⟨17214486211908730880, 17214486211908730880, 2, 0, 4, 0, 0, 0⟩,
  ⟨17214486211908730880, 17214486211908730880, 4, 0, 2, 0, 0, 0⟩,
  ⟨-8513171082525987840, -8513171082525987840, 0, 1, 0, 1, 1, 0⟩,
  ⟨-8513171082525987840, -8513171082525987840, 0, 1, 0, 1, 1, 0⟩,
  ⟨-12824542629526521856, -12824542629526521856, 0, 1, 2, 1, 1, 0⟩,
  ⟨-12824542629526521856, -12824542629526521856, 2, 1, 0, 1, 1, 0⟩,
  ⟨-15483482998722416640, -15483482998722416640, 0, 1, 4, 1, 1, 0⟩,
  ⟨-15483482998722416640, -15483482998722416640, 4, 1, 0, 1, 1, 0⟩,
  ⟨266081081938557312, 266081081938557312, 2, 1, 2, 1, 1, 0⟩,
  ⟨266081081938557312, 266081081938557312, 2, 1, 2, 1, 1, 0⟩,
  ⟨60597315751728880, 60597315751728880, 0, 2, 0, 2, 2, 0⟩,
  ⟨60597315751728880, 60597315751728880, 0, 2, 0, 2, 2, 0⟩,
  ⟨-2466837656056472576, -2466837656056472576, 0, 2, 2, 2, 2, 0⟩,
  ⟨-2466837656056472576, -2466837656056472576, 2, 2, 0, 2, 2, 0⟩,
  ⟨-3768292367450888704, -3768292367450888704, 0, 3, 0, 3, 3, 0⟩,
  ⟨-3768292367450888704, -3768292367450888704, 0, 3, 0, 3, 3, 0⟩
]
def ZAA : List ZMono := [
  ⟨-45219508409410664448, -45219508409410664448, 2, 1, 0, 3, 3, 0⟩,
  ⟨22609754204705332224, 22609754204705332224, 0, 3, 0, 3, 3, 0⟩,
  ⟨0, 0, 1, 3, 0, 3, 3, 0⟩,
  ⟨0, 0, 0, 5, 0, 3, 3, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 4, 0, 0, 2, 2, 0⟩,
  ⟨29602051872677670912, 29602051872677670912, 2, 2, 0, 2, 2, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 0, 4, 0, 2, 2, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 2, 0, 2, 2, 2, 0⟩,
  ⟨4933675312112945152, 4933675312112945152, 0, 2, 2, 2, 2, 0⟩,
  ⟨0, 0, 1, 2, 2, 2, 2, 0⟩,
  ⟨0, 0, 0, 4, 2, 2, 2, 0⟩,
  ⟨242389263006915520, 242389263006915520, 2, 0, 0, 2, 2, 0⟩,
  ⟨-242389263006915520, -242389263006915520, 0, 2, 0, 2, 2, 0⟩,
  ⟨0, 0, 1, 2, 0, 2, 2, 0⟩,
  ⟨0, 0, 4, 0, 2, 1, 1, 0⟩,
  ⟨-3725135147139802368, -3725135147139802368, 2, 1, 2, 1, 1, 0⟩,
  ⟨1064324327754229248, 1064324327754229248, 0, 3, 2, 1, 1, 0⟩,
  ⟨0, 0, 6, 0, 0, 1, 1, 0⟩,
  ⟨201285278983391416320, 201285278983391416320, 4, 1, 0, 1, 1, 0⟩,
  ⟨-185801795984668999680, -185801795984668999680, 2, 3, 0, 1, 1, 0⟩,
  ⟨0, 0, 2, 0, 4, 1, 1, 0⟩,
  ⟨15483482998722416640, 15483482998722416640, 0, 1, 4, 1, 1, 0⟩,
  ⟨0, 0, 1, 1, 4, 1, 1, 0⟩,
  ⟨0, 0, 0, 3, 4, 1, 1, 0⟩,
  ⟨0, 0, 4, 0, 0, 1, 1, 0⟩,
  ⟨89771798406685652992, 89771798406685652992, 2, 1, 0, 1, 1, 0⟩,
  ⟨-25649085259053043712, -25649085259053043712, 0, 3, 0, 1, 1, 0⟩,
  ⟨0, 0, 2, 0, 2, 1, 1, 0⟩,
  ⟨12824542629526521856, 12824542629526521856, 0, 1, 2, 1, 1, 0⟩,
  ⟨0, 0, 1, 1, 2, 1, 1, 0⟩,
  ⟨0, 0, 2, 0, 0, 1, 1, 0⟩,
  ⟨17026342165051975680, 17026342165051975680, 0, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 1, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 6, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 4, 1, 2, 0, 0, 0⟩,
  ⟨-68857944847634923520, -68857944847634923520, 4, 0, 2, 0, 0, 0⟩,
  ⟨206573834542904770560, 206573834542904770560, 2, 2, 2, 0, 0, 0⟩,
  ⟨0, 0, 4, 0, 4, 0, 0, 0⟩,
  ⟨0, 0, 2, 1, 4, 0, 0, 0⟩,
  ⟨-34428972423817461760, -34428972423817461760, 2, 0, 4, 0, 0, 0⟩,
  ⟨34428972423817461760, 34428972423817461760, 0, 2, 4, 0, 0, 0⟩,
  ⟨0, 0, 2, 1, 2, 0, 0, 0⟩,
  ⟨26878506983582072832, 26878506983582072832, 2, 0, 2, 0, 0, 0⟩,
  ⟨-26878506983582072832, -26878506983582072832, 0, 2, 2, 0, 0, 0⟩,
  ⟨0, 0, 8, 0, 0, 0, 0, 0⟩,
  ⟨0, 0, 6, 1, 0, 0, 0, 0⟩,
  ⟨83360941519748100096, 83360941519748100096, 6, 0, 0, 0, 0, 0⟩,
  ⟨-416804707598740500480, -416804707598740500480, 4, 2, 0, 0, 0, 0⟩,
  ⟨0, 0, 2, 0, 6, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 6, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 6, 0, 0, 0⟩,
  ⟨0, 0, 0, 2, 6, 0, 0, 0⟩,
  ⟨0, 0, 4, 1, 0, 0, 0, 0⟩,
  ⟨-8701531322399618048, -8701531322399618048, 4, 0, 0, 0, 0, 0⟩,
  ⟨26104593967198854144, 26104593967198854144, 2, 2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 4, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 4, 0, 0, 0⟩,
  ⟨0, 0, 2, 1, 0, 0, 0, 0⟩,
  ⟨-2723932334193339392, -2723932334193339392, 2, 0, 0, 0, 0, 0⟩,
  ⟨2723932334193339392, 2723932334193339392, 0, 2, 0, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 2, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 0, 1, 0, 0, 0, 0⟩,
  ⟨0, 0, 1, 0, 0, 0, 0, 0⟩
]
def ZBB : List ZMono := [
  ⟨-45219508409410664448, -45219508409410664448, 0, 3, 2, 1, 3, 0⟩,
  ⟨22609754204705332224, 22609754204705332224, 0, 3, 0, 3, 3, 0⟩,
  ⟨0, 0, 0, 3, 1, 3, 3, 0⟩,
  ⟨0, 0, 0, 3, 0, 5, 3, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 2, 2, 2, 0, 2, 0⟩,
  ⟨4933675312112945152, 4933675312112945152, 2, 2, 0, 2, 2, 0⟩,
  ⟨0, 0, 2, 2, 1, 2, 2, 0⟩,
  ⟨0, 0, 2, 2, 0, 4, 2, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 0, 2, 4, 0, 2, 0⟩,
  ⟨29602051872677670912, 29602051872677670912, 0, 2, 2, 2, 2, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 0, 2, 0, 4, 2, 0⟩,
  ⟨242389263006915520, 242389263006915520, 0, 2, 2, 0, 2, 0⟩,
  ⟨-242389263006915520, -242389263006915520, 0, 2, 0, 2, 2, 0⟩,
  ⟨0, 0, 0, 2, 1, 2, 2, 0⟩,
  ⟨0, 0, 2, 1, 4, 0, 1, 0⟩,
  ⟨-3725135147139802368, -3725135147139802368, 2, 1, 2, 1, 1, 0⟩,
  ⟨1064324327754229248, 1064324327754229248, 2, 1, 0, 3, 1, 0⟩,
  ⟨0, 0, 4, 1, 2, 0, 1, 0⟩,
  ⟨15483482998722416640, 15483482998722416640, 4, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 4, 1, 1, 1, 1, 0⟩,
  ⟨0, 0, 4, 1, 0, 3, 1, 0⟩,
  ⟨0, 0, 0, 1, 6, 0, 1, 0⟩,
  ⟨201285278983391416320, 201285278983391416320, 0, 1, 4, 1, 1, 0⟩,
  ⟨-185801795984668999680, -185801795984668999680, 0, 1, 2, 3, 1, 0⟩,
  ⟨0, 0, 2, 1, 2, 0, 1, 0⟩,
  ⟨12824542629526521856, 12824542629526521856, 2, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 2, 1, 1, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 4, 0, 1, 0⟩,
  ⟨89771798406685652992, 89771798406685652992, 0, 1, 2, 1, 1, 0⟩,
  ⟨-25649085259053043712, -25649085259053043712, 0, 1, 0, 3, 1, 0⟩,
  ⟨0, 0, 0, 1, 2, 0, 1, 0⟩,
  ⟨17026342165051975680, 17026342165051975680, 0, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 1, 1, 1, 0⟩,
  ⟨0, 0, 4, 0, 4, 0, 0, 0⟩,
  ⟨0, 0, 4, 0, 2, 1, 0, 0⟩,
  ⟨-34428972423817461760, -34428972423817461760, 4, 0, 2, 0, 0, 0⟩,
  ⟨34428972423817461760, 34428972423817461760, 4, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 2, 0, 6, 0, 0, 0⟩,
  ⟨0, 0, 2, 0, 4, 1, 0, 0⟩,
  ⟨-68857944847634923520, -68857944847634923520, 2, 0, 4, 0, 0, 0⟩,
  ⟨206573834542904770560, 206573834542904770560, 2, 0, 2, 2, 0, 0⟩,
  ⟨0, 0, 2, 0, 2, 1, 0, 0⟩,
  ⟨26878506983582072832, 26878506983582072832, 2, 0, 2, 0, 0, 0⟩,
  ⟨-26878506983582072832, -26878506983582072832, 2, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 6, 0, 2, 0, 0, 0⟩,
  ⟨0, 0, 6, 0, 0, 1, 0, 0⟩,
  ⟨0, 0, 6, 0, 1, 0, 0, 0⟩,
  ⟨0, 0, 6, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 0, 0, 8, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 6, 1, 0, 0⟩,
  ⟨83360941519748100096, 83360941519748100096, 0, 0, 6, 0, 0, 0⟩,
  ⟨-416804707598740500480, -416804707598740500480, 0, 0, 4, 2, 0, 0⟩,
  ⟨0, 0, 4, 0, 0, 1, 0, 0⟩,
  ⟨0, 0, 4, 0, 1, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 4, 1, 0, 0⟩,
  ⟨-8701531322399618048, -8701531322399618048, 0, 0, 4, 0, 0, 0⟩,
  ⟨26104593967198854144, 26104593967198854144, 0, 0, 2, 2, 0, 0⟩,
  ⟨0, 0, 2, 0, 0, 1, 0, 0⟩,
  ⟨0, 0, 2, 0, 1, 0, 0, 0⟩,
  ⟨0, 0, 0, 0, 2, 1, 0, 0⟩,
  ⟨-2723932334193339392, -2723932334193339392, 0, 0, 2, 0, 0, 0⟩,
  ⟨2723932334193339392, 2723932334193339392, 0, 0, 0, 2, 0, 0⟩,
  ⟨0, 0, 0, 0, 0, 1, 0, 0⟩,
  ⟨0, 0, 0, 0, 1, 0, 0, 0⟩
]
def ZGG : List ZMono := [
  ⟨0, 0, 0, 3, 0, 3, 5, 0⟩,
  ⟨0, 0, 0, 3, 0, 3, 3, 1⟩,
  ⟨22609754204705332224, 22609754204705332224, 0, 3, 0, 3, 3, 0⟩,
  ⟨-45219508409410664448, -45219508409410664448, 0, 3, 0, 3, 1, 2⟩,
  ⟨0, 0, 2, 2, 0, 2, 4, 0⟩,
  ⟨0, 0, 2, 2, 0, 2, 2, 1⟩,
  ⟨4933675312112945152, 4933675312112945152, 2, 2, 0, 2, 2, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 2, 2, 0, 2, 0, 2⟩,
  ⟨0, 0, 0, 2, 2, 2, 4, 0⟩,
  ⟨0, 0, 0, 2, 2, 2, 2, 1⟩,
  ⟨4933675312112945152, 4933675312112945152, 0, 2, 2, 2, 2, 0⟩,
  ⟨-4933675312112945152, -4933675312112945152, 0, 2, 2, 2, 0, 2⟩,
  ⟨0, 0, 0, 2, 0, 2, 4, 0⟩,
  ⟨0, 0, 0, 2, 0, 2, 2, 1⟩,
  ⟨-242389263006915520, -242389263006915520, 0, 2, 0, 2, 2, 0⟩,
  ⟨242389263006915520, 242389263006915520, 0, 2, 0, 2, 0, 2⟩,
  ⟨0, 0, 2, 1, 2, 1, 3, 0⟩,
  ⟨0, 0, 2, 1, 2, 1, 1, 1⟩,
  ⟨-532162163877114624, -532162163877114624, 2, 1, 2, 1, 1, 0⟩,
  ⟨0, 0, 2, 1, 2, 1, 0, 2⟩,
  ⟨0, 0, 4, 1, 0, 1, 3, 0⟩,
  ⟨0, 0, 4, 1, 0, 1, 1, 1⟩,
  ⟨15483482998722416640, 15483482998722416640, 4, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 4, 1, 0, 1, 0, 2⟩,
  ⟨0, 0, 0, 1, 4, 1, 3, 0⟩,
  ⟨0, 0, 0, 1, 4, 1, 1, 1⟩,
  ⟨15483482998722416640, 15483482998722416640, 0, 1, 4, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 4, 1, 0, 2⟩,
  ⟨0, 0, 2, 1, 0, 1, 3, 0⟩,
  ⟨0, 0, 2, 1, 0, 1, 1, 1⟩,
  ⟨12824542629526521856, 12824542629526521856, 2, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 2, 1, 0, 1, 0, 2⟩,
  ⟨0, 0, 0, 1, 2, 1, 3, 0⟩,
  ⟨0, 0, 0, 1, 2, 1, 1, 1⟩,
  ⟨12824542629526521856, 12824542629526521856, 0, 1, 2, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 2, 1, 0, 2⟩,
  ⟨0, 0, 0, 1, 0, 1, 3, 0⟩,
  ⟨0, 0, 0, 1, 0, 1, 1, 1⟩,
  ⟨17026342165051975680, 17026342165051975680, 0, 1, 0, 1, 1, 0⟩,
  ⟨0, 0, 0, 1, 0, 1, 0, 2⟩,
  ⟨0, 0, 4, 0, 2, 0, 2, 0⟩,
  ⟨0, 0, 4, 0, 2, 0, 0, 1⟩,
  ⟨0, 0, 4, 0, 2, 0, 1, 0⟩,
  ⟨0, 0, 4, 0, 2, 0, 0, 2⟩,
  ⟨0, 0, 2, 0, 4, 0, 2, 0⟩,
  ⟨0, 0, 2, 0, 4, 0, 0, 1⟩,
  ⟨0, 0, 2, 0, 4, 0, 1, 0⟩,
  ⟨0, 0, 2, 0, 4, 0, 0, 2⟩,
  ⟨0, 0, 2, 0, 2, 0, 2, 0⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 1⟩,
  ⟨0, 0, 2, 0, 2, 0, 1, 0⟩,
  ⟨0, 0, 2, 0, 2, 0, 0, 2⟩,
  ⟨0, 0, 6, 0, 0, 0, 2, 0⟩,
  ⟨0, 0, 6, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 6, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 6, 0, 0, 0, 0, 2⟩,
  ⟨0, 0, 0, 0, 6, 0, 2, 0⟩,
  ⟨0, 0, 0, 0, 6, 0, 0, 1⟩,
  ⟨0, 0, 0, 0, 6, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 6, 0, 0, 2⟩,
  ⟨0, 0, 4, 0, 0, 0, 2, 0⟩,
  ⟨0, 0, 4, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 4, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 4, 0, 0, 0, 0, 2⟩,
  ⟨0, 0, 0, 0, 4, 0, 2, 0⟩,
  ⟨0, 0, 0, 0, 4, 0, 0, 1⟩,
  ⟨0, 0, 0, 0, 4, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 4, 0, 0, 2⟩,
  ⟨0, 0, 2, 0, 0, 0, 2, 0⟩,
  ⟨0, 0, 2, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 2, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 2, 0, 0, 0, 0, 2⟩,
  ⟨0, 0, 0, 0, 2, 0, 2, 0⟩,
  ⟨0, 0, 0, 0, 2, 0, 0, 1⟩,
  ⟨0, 0, 0, 0, 2, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 2, 0, 0, 2⟩,
  ⟨0, 0, 0, 0, 0, 0, 2, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 1⟩,
  ⟨0, 0, 0, 0, 0, 0, 1, 0⟩,
  ⟨0, 0, 0, 0, 0, 0, 0, 2⟩
]

theorem encl_P8 : enclAll ZP8 P8 9 = true := by decide +kernel
theorem encl_AA : enclAll ZAA (normP (dA (dA P8))) 9 = true := by decide +kernel
theorem encl_BB : enclAll ZBB (normP (dB (dB P8))) 9 = true := by decide +kernel
theorem encl_GG : enclAll ZGG (normP (dG (dG P8))) 9 = true := by decide +kernel
theorem encl_Pt : enclAll ZPt Pt 9 = true := by decide +kernel
end Thomson.AngleCert


/-! ## Soundness of the integer cell check and the degree-8 angle bound -/

namespace Thomson.AngleCert
open Real Set

theorem encl_ok_AA : enclAll ZAA (normP (dA (dA P8))) 9 = true := encl_AA
theorem encl_ok_BB : enclAll ZBB (normP (dB (dB P8))) 9 = true := encl_BB
theorem encl_ok_GG : enclAll ZGG (normP (dG (dG P8))) 9 = true := encl_GG

theorem K_le {Z : List ZMono} {Q : List Mono} (he : enclAll Z (normP Q) 9 = true) {B : ZBox} {a b g : ℝ}
    (hB : B.mem a b g) : -(((KZ (ztiv Z (B.tab 9)) : ℤ) : ℝ) / SC) ≤ tev Q a b g := by
  have hS := SC_pos
  have h := (ztiv_mem he hB).1
  rw [tev_normP] at h
  have hk : -(((KZ (ztiv Z (B.tab 9))) : ℤ) : ℝ) ≤ ((ztiv Z (B.tab 9)).lo : ℝ) := by
    have : -(KZ (ztiv Z (B.tab 9))) ≤ (ztiv Z (B.tab 9)).lo := by
      simp only [KZ]; have := le_max_right 0 (-(ztiv Z (B.tab 9)).lo); linarith
    exact_mod_cast this
  have h2 : ((ztiv Z (B.tab 9)).lo : ℝ) / SC ≤ tev Q a b g := (div_le_iff₀ hS).mpr h
  have h3 : -(((KZ (ztiv Z (B.tab 9))) : ℤ) : ℝ) / SC ≤ ((ztiv Z (B.tab 9)).lo : ℝ) / SC :=
    div_le_div_of_nonneg_right hk hS.le
  rw [neg_div] at h3; linarith

theorem gLo_le (r : ℕ) : ((gLo r : ℤ) : ℝ) ≤ deg r * SC := by
  have hS := SC_pos
  have f : ((gLo r : ℤ) : ℝ) ≤ (((r : ℚ) * piLoQ / 180 * SC : ℚ) : ℝ) := by
    unfold gLo; exact_mod_cast Int.floor_le _
  have hp := pi_lo'
  push_cast at f
  unfold deg; simp only [piLoQ] at f hp; push_cast at f hp
  have hr : (0 : ℝ) ≤ r := by positivity
  have : (r : ℝ) * (3141592 / 1000000) / 180 * SC ≤ (r : ℝ) * π / 180 * SC := by
    apply mul_le_mul_of_nonneg_right _ hS.le
    apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
  linarith

theorem corner_le {p q r : ℕ} (hp : p ≤ 180) (hq : q ≤ 180) (hr : r ≤ 180) :
    Fval P8 (deg p) (deg q) (deg r) * SC ≤ ((cornerZ ZP8 p q r : ℤ) : ℝ) := by
  have hm : (ptBoxZ p q r).mem (deg p) (deg q) (deg r) :=
    ⟨(tb_mem p hp).1, (tb_mem p hp).2, (tb_mem q hq).1, (tb_mem q hq).2, (tb_mem r hr).1, (tb_mem r hr).2⟩
  have h1 := (ztiv_mem encl_P8 hm).2
  have h2 := gLo_le r
  simp only [Fval, cornerZ]; push_cast; nlinarith

theorem deg_add (m d : ℕ) : deg (m + d) = deg m + deg d := by unfold deg; push_cast; ring

theorem deg_len (m d : ℕ) : deg (m + d) - deg m ≤ (d : ℝ) * ((piHiQ : ℚ) : ℝ) / 180 := by
  have hp := pi_hi'
  rw [deg_add]; unfold deg; simp only [piHiQ] at hp ⊢; push_cast at hp ⊢
  have h0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have : (d : ℝ) * π ≤ (d : ℝ) * (3141593 / 1000000) := mul_le_mul_of_nonneg_left hp.le h0
  linarith

theorem curv_le {K : ℤ} (hK : 0 ≤ K) {D L : ℝ} (hD : 0 ≤ D) (hDL : D ≤ L) :
    ((K : ℝ) / SC) * D ^ 2 / 8 ≤ (K : ℝ) * L ^ 2 / 8 / SC := by
  have hS := SC_pos
  have hK' : (0:ℝ) ≤ K := by exact_mod_cast hK
  have hp : D ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hD hDL 2
  have : (K : ℝ) * D ^ 2 ≤ (K : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_left hp hK'
  rw [div_mul_eq_mul_div, div_div, div_div, mul_comm ((SC : ℤ) : ℝ) 8]
  exact div_le_div_of_nonneg_right this (by positivity)

theorem KZ_nonneg (I : ZI) : 0 ≤ KZ I := le_max_left _ _

theorem cellOKZ_sound {i j k : ℕ} (hi : i < 17) (hj : j < 17) (hk : k < 24)
    (hok : cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) i j k = true) {a b g : ℝ}
    (ha : a ∈ Icc (deg (55 + 3 * i)) (deg (58 + 3 * i)))
    (hb : b ∈ Icc (deg (55 + 3 * j)) (deg (58 + 3 * j)))
    (hg : g ∈ Icc (deg (36 + 6 * k)) (deg (42 + 6 * k)))
    (ht : (Lq : ℝ) ≤ cos a * cos b + cos g * sin a * sin b ∧ cos a * cos b + cos g * sin a * sin b ≤ Mq) :
    Fval P8 a b g ≤ 2099 / 100000 := by
  have hS := SC_pos
  have memAt : ∀ {a' b' g' : ℝ}, a' ∈ Icc (deg (55 + 3 * i)) (deg (58 + 3 * i)) →
      b' ∈ Icc (deg (55 + 3 * j)) (deg (58 + 3 * j)) → g' ∈ Icc (deg (36 + 6 * k)) (deg (42 + 6 * k)) →
      (cellBoxZ i j k).mem a' b' g' := fun ha hb hg =>
    ⟨cosZ_mem (by omega) (by omega) ha, sinZ_mem (by omega) (by omega) ha,
     cosZ_mem (by omega) (by omega) hb, sinZ_mem (by omega) (by omega) hb,
     cosZ_mem (by omega) (by omega) hg, sinZ_mem (by omega) (by omega) hg⟩
  have hB := memAt ha hb hg
  have hT := ztiv_mem encl_Pt hB
  rw [tev_Pt] at hT
  simp only [cellOKZ, Bool.or_eq_true, decide_eq_true_eq] at hok
  rcases hok with (h | h) | h
  · exfalso
    have h' : (((ztiv ZPt ((cellBoxZ i j k).tab 9)).hi : ℚ) : ℝ) < ((Lq * SC : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'; nlinarith [hT.2, ht.1]
  · exfalso
    have h' : ((Mq * SC : ℚ) : ℝ) < (((ztiv ZPt ((cellBoxZ i j k).tab 9)).lo : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'; nlinarith [hT.1, ht.2]
  · set T := (cellBoxZ i j k).tab 9 with hTdef
    set KA : ℝ := ((KZ (ztiv ZAA T) : ℤ) : ℝ) / SC
    set KB : ℝ := ((KZ (ztiv ZBB T) : ℤ) : ℝ) / SC
    set KG : ℝ := ((KZ (ztiv ZGG T) : ℤ) : ℝ) / SC
    have KA0 : 0 ≤ KA := div_nonneg (by exact_mod_cast le_max_left _ _) hS.le
    have KB0 : 0 ≤ KB := div_nonneg (by exact_mod_cast le_max_left _ _) hS.le
    have KG0 : 0 ≤ KG := div_nonneg (by exact_mod_cast le_max_left _ _) hS.le
    set V : ℤ := max (max (max (cornerZ ZP8 (55 + 3 * i) (55 + 3 * j) (36 + 6 * k))
                (cornerZ ZP8 (55 + 3 * i) (55 + 3 * j) (42 + 6 * k)))
              (max (cornerZ ZP8 (55 + 3 * i) (58 + 3 * j) (36 + 6 * k))
                (cornerZ ZP8 (55 + 3 * i) (58 + 3 * j) (42 + 6 * k))))
            (max (max (cornerZ ZP8 (58 + 3 * i) (55 + 3 * j) (36 + 6 * k))
                (cornerZ ZP8 (58 + 3 * i) (55 + 3 * j) (42 + 6 * k)))
              (max (cornerZ ZP8 (58 + 3 * i) (58 + 3 * j) (36 + 6 * k))
                (cornerZ ZP8 (58 + 3 * i) (58 + 3 * j) (42 + 6 * k)))) with hV
    have hcorner : ∀ a' ∈ ({deg (55 + 3 * i), deg (58 + 3 * i)} : Set ℝ),
        ∀ b' ∈ ({deg (55 + 3 * j), deg (58 + 3 * j)} : Set ℝ),
        ∀ g' ∈ ({deg (36 + 6 * k), deg (42 + 6 * k)} : Set ℝ), Fval P8 a' b' g' ≤ (V : ℝ) / SC := by
      intro a' ha' b' hb' g' hg'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha' hb' hg'
      rw [le_div_iff₀ hS]
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;> rcases hg' with rfl | rfl <;>
      · refine le_trans (corner_le (by omega) (by omega) (by omega)) ?_
        exact_mod_cast (by simp only [hV, le_max_iff, le_refl, true_or, or_true])
    have hcb := cell_bound P8 (deg_mono (by omega : 55 + 3 * i ≤ 58 + 3 * i))
      (deg_mono (by omega : 55 + 3 * j ≤ 58 + 3 * j)) (deg_mono (by omega : 36 + 6 * k ≤ 42 + 6 * k))
      KA0 KB0 KG0
      (fun a' ha' b' hb' g' hg' => K_le encl_ok_AA (memAt ha' hb' hg'))
      (fun a' ha' b' hb' g' hg' => K_le encl_ok_BB (memAt ha' hb' hg'))
      (fun a' ha' b' hb' g' hg' => K_le encl_ok_GG (memAt ha' hb' hg')) hcorner ha hb hg
    have lA := deg_len (55 + 3 * i) 3
    have lB := deg_len (55 + 3 * j) 3
    have lG := deg_len (36 + 6 * k) 6
    rw [show 55 + 3 * i + 3 = 58 + 3 * i by omega] at lA
    rw [show 55 + 3 * j + 3 = 58 + 3 * j by omega] at lB
    rw [show 36 + 6 * k + 6 = 42 + 6 * k by omega] at lG
    have n1 : 0 ≤ deg (58 + 3 * i) - deg (55 + 3 * i) := sub_nonneg.mpr (deg_mono (by omega))
    have n2 : 0 ≤ deg (58 + 3 * j) - deg (55 + 3 * j) := sub_nonneg.mpr (deg_mono (by omega))
    have n3 : 0 ≤ deg (42 + 6 * k) - deg (36 + 6 * k) := sub_nonneg.mpr (deg_mono (by omega))
    have eA := curv_le (KZ_nonneg (ztiv ZAA T)) n1 lA
    have eB := curv_le (KZ_nonneg (ztiv ZBB T)) n2 lB
    have eG := curv_le (KZ_nonneg (ztiv ZGG T)) n3 lG
    have hfin : (((V : ℚ) + (KZ (ztiv ZAA T) : ℚ) * (3 * piHiQ / 180) ^ 2 / 8 +
        (KZ (ztiv ZBB T) : ℚ) * (3 * piHiQ / 180) ^ 2 / 8 + (KZ (ztiv ZGG T) : ℚ) * (6 * piHiQ / 180) ^ 2 / 8 : ℚ) : ℝ) ≤
        (((2099 / 100000 : ℚ) * SC : ℚ) : ℝ) := by exact_mod_cast h
    have hsum : (V : ℝ) / SC + ((KZ (ztiv ZAA T) : ℤ) : ℝ) * ((3 : ℕ) * ((piHiQ : ℚ) : ℝ) / 180) ^ 2 / 8 / SC +
        ((KZ (ztiv ZBB T) : ℤ) : ℝ) * ((3 : ℕ) * ((piHiQ : ℚ) : ℝ) / 180) ^ 2 / 8 / SC +
        ((KZ (ztiv ZGG T) : ℤ) : ℝ) * ((6 : ℕ) * ((piHiQ : ℚ) : ℝ) / 180) ^ 2 / 8 / SC ≤ 2099 / 100000 := by
      rw [← add_div, ← add_div, ← add_div, div_le_iff₀ hS]
      push_cast at hfin ⊢; linarith
    linarith

/-! ### Covering -/

theorem deg_mul (d i : ℕ) : deg (d * i) = (i : ℝ) * deg d := by unfold deg; push_cast; ring

noncomputable def gidx (m0 d n : ℕ) (x : ℝ) : ℕ := min (n - 1) ⌊(x - deg m0) / deg d⌋₊

theorem gidx_lt (m0 d n : ℕ) (hn : 0 < n) (x : ℝ) : gidx m0 d n x < n := by
  unfold gidx; omega

theorem gidx_mono (m0 d n : ℕ) {x y : ℝ} (h : x ≤ y) (hd : 0 < d) : gidx m0 d n x ≤ gidx m0 d n y := by
  unfold gidx
  have hdd : 0 < deg d := by
    unfold deg; exact div_pos (mul_pos (by exact_mod_cast hd) Real.pi_pos) (by norm_num)
  apply min_le_min_left
  apply Nat.floor_le_floor
  exact div_le_div_of_nonneg_right (by linarith) hdd.le

theorem gidx_mem (m0 d n : ℕ) (hd : 0 < d) (hn : 0 < n) {x : ℝ} (h0 : deg m0 ≤ x)
    (h1 : x ≤ deg (m0 + d * n)) :
    x ∈ Icc (deg (m0 + d * gidx m0 d n x)) (deg (m0 + d * gidx m0 d n x + d)) := by
  have hdd : 0 < deg d := by
    unfold deg; exact div_pos (mul_pos (by exact_mod_cast hd) Real.pi_pos) (by norm_num)
  set y := (x - deg m0) / deg d with hy
  have y0 : 0 ≤ y := div_nonneg (by linarith) hdd.le
  have yn : y ≤ n := by
    rw [hy, div_le_iff₀ hdd]; rw [deg_add, deg_mul] at h1; linarith
  have hx : x = deg m0 + y * deg d := by rw [hy]; field_simp; ring
  set i := gidx m0 d n x with hi
  have hiy : (i : ℝ) ≤ y := by
    have : i ≤ ⌊y⌋₊ := by rw [hi]; unfold gidx; exact min_le_right _ _
    exact le_trans (by exact_mod_cast this) (Nat.floor_le y0)
  have hyi : y ≤ (i : ℝ) + 1 := by
    rcases le_or_gt ⌊y⌋₊ (n - 1) with hf | hf
    · have : i = ⌊y⌋₊ := by rw [hi]; unfold gidx; exact min_eq_right hf
      rw [this]; exact (Nat.lt_floor_add_one y).le
    · have : i = n - 1 := by rw [hi]; unfold gidx; exact min_eq_left hf.le
      rw [this]; have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [this]; linarith
  rw [deg_add, deg_add, deg_add, deg_mul]
  constructor <;> nlinarith

/-- Cell checks for all symmetric cells, given as a hypothesis here. -/
def AllCells8 : Prop := ∀ i, i < 17 → ∀ j, j < 17 → i ≤ j → ∀ k, k < 24 →
  cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) i j k = true

theorem tev_P8_symm (a b g : ℝ) : tev P8 a b g = tev P8 b a g := by
  simp only [tev, P8, Mono.ev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring

/-- **Degree-8 angle bound** on the whole angle box, given the cell checks. -/
theorem angle8_of_cells (hc : AllCells8) {a b g : ℝ} (ha : deg 55 ≤ a ∧ a ≤ deg 106)
    (hb : deg 55 ≤ b ∧ b ≤ deg 106) (hg : deg 36 ≤ g ∧ g ≤ deg 180)
    (ht : (Lq : ℝ) ≤ cos a * cos b + cos g * sin a * sin b ∧ cos a * cos b + cos g * sin a * sin b ≤ Mq) :
    Fval P8 a b g ≤ 2099 / 100000 := by
  wlog hab : a ≤ b generalizing a b
  · have := this hb ha (by constructor <;> linarith [ht.1, ht.2]) (le_of_lt (not_le.mp hab))
    simp only [Fval] at this ⊢; rw [tev_P8_symm]; exact this
  have e106 : (106 : ℕ) = 55 + 3 * 17 := by norm_num
  have e180 : (180 : ℕ) = 36 + 6 * 24 := by norm_num
  have ma := gidx_mem 55 3 17 (by norm_num) (by norm_num) ha.1 (by rw [← e106]; exact ha.2)
  have mb := gidx_mem 55 3 17 (by norm_num) (by norm_num) hb.1 (by rw [← e106]; exact hb.2)
  have mg := gidx_mem 36 6 24 (by norm_num) (by norm_num) hg.1 (by rw [← e180]; exact hg.2)
  have hi := gidx_lt 55 3 17 (by norm_num) a
  have hj := gidx_lt 55 3 17 (by norm_num) b
  have hk := gidx_lt 36 6 24 (by norm_num) g
  have hij := gidx_mono 55 3 17 hab (by norm_num)
  have hok := hc _ hi _ hj hij _ hk
  refine cellOKZ_sound hi hj hk hok ?_ ?_ ?_ ht
  · rw [show 58 + 3 * gidx 55 3 17 a = 55 + 3 * gidx 55 3 17 a + 3 by omega]; exact ma
  · rw [show 58 + 3 * gidx 55 3 17 b = 55 + 3 * gidx 55 3 17 b + 3 by omega]; exact mb
  · rw [show 42 + 6 * gidx 36 6 24 g = 36 + 6 * gidx 36 6 24 g + 6 by omega]; exact mg

end Thomson.AngleCert


/-! # Degree 7 angle certificate, part A: generic bounds, `(u,v,t)` polynomials, the face angle -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

/-! ## One-dimensional bound with local derivatives -/

theorem upper_1d_loc {f f' f'' : ℝ → ℝ} {x0 x1 K : ℝ} (hx : x0 ≤ x1) (hK0 : 0 ≤ K)
    (hf : ∀ x ∈ Icc x0 x1, HasDerivAt f (f' x) x) (hf' : ∀ x ∈ Icc x0 x1, HasDerivAt f' (f'' x) x)
    (hK : ∀ x ∈ Icc x0 x1, -K ≤ f'' x) {x : ℝ} (hxm : x ∈ Icc x0 x1) :
    f x ≤ max (f x0) (f x1) + K * (x1 - x0) ^ 2 / 8 := by
  set h : ℝ → ℝ := fun s => f s - K * ((s - x0) * (x1 - s)) / 2 with hh
  have hd1 : ∀ s ∈ Icc x0 x1, HasDerivAt h (f' s - K * (x1 + x0 - 2 * s) / 2) s := by
    intro s hs
    have := ((hf s hs).sub ((((hasDerivAt_id s).sub_const x0).mul
      ((hasDerivAt_const s x1).sub (hasDerivAt_id s))).const_mul K |>.div_const 2))
    convert this using 1
    simp only [Pi.sub_apply, Pi.mul_apply, id]; ring
  have hd2 : ∀ s ∈ Icc x0 x1,
      HasDerivAt (fun s => f' s - K * (x1 + x0 - 2 * s) / 2) (f'' s + K) s := by
    intro s hs
    have := (hf' s hs).sub ((((hasDerivAt_const s (x1 + x0)).sub
      ((hasDerivAt_id s).const_mul 2)).const_mul K).div_const 2)
    convert this using 1
    ring
  have hconv : ConvexOn ℝ (Icc x0 x1) h := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc x0 x1)
    · exact fun s hs => (hd1 s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hd1 s (interior_subset hs)).hasDerivWithinAt
    · exact fun s hs => (hd2 s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      linarith [hK s (interior_subset hs)]
  have hseg : x ∈ segment ℝ x0 x1 := by rw [segment_eq_Icc hx]; exact hxm
  have hle := hconv.le_on_segment (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hseg
  have e0 : h x0 = f x0 := by simp [hh]
  have e1 : h x1 = f x1 := by simp [hh]
  rw [e0, e1] at hle
  have hq : (x - x0) * (x1 - x) ≤ (x1 - x0) ^ 2 / 4 := by nlinarith [sq_nonneg (2 * x - x0 - x1)]
  have : f x = h x + K * ((x - x0) * (x1 - x)) / 2 := by simp [hh]
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_left hq hK0]

/-- Generic cell bound from corner values and lower bounds on the three axis second derivatives. -/
theorem cell_bound_gen (F Fu Fuu Fv Fvv Ft Ftt : ℝ → ℝ → ℝ → ℝ)
    {u0 u1 v0 v1 t0 t1 V KU KV KT : ℝ}
    (hu : u0 ≤ u1) (hv : v0 ≤ v1) (ht : t0 ≤ t1) (hKU : 0 ≤ KU) (hKV : 0 ≤ KV) (hKT : 0 ≤ KT)
    (dU : ∀ u ∈ Icc u0 u1, ∀ v ∈ Icc v0 v1, ∀ t ∈ Icc t0 t1,
      HasDerivAt (fun x => F x v t) (Fu u v t) u ∧ HasDerivAt (fun x => Fu x v t) (Fuu u v t) u ∧
        -KU ≤ Fuu u v t)
    (dV : ∀ u ∈ Icc u0 u1, ∀ v ∈ Icc v0 v1, ∀ t ∈ Icc t0 t1,
      HasDerivAt (fun y => F u y t) (Fv u v t) v ∧ HasDerivAt (fun y => Fv u y t) (Fvv u v t) v ∧
        -KV ≤ Fvv u v t)
    (dT : ∀ u ∈ Icc u0 u1, ∀ v ∈ Icc v0 v1, ∀ t ∈ Icc t0 t1,
      HasDerivAt (fun s => F u v s) (Ft u v t) t ∧ HasDerivAt (fun s => Ft u v s) (Ftt u v t) t ∧
        -KT ≤ Ftt u v t)
    (hV : ∀ u ∈ ({u0, u1} : Set ℝ), ∀ v ∈ ({v0, v1} : Set ℝ), ∀ t ∈ ({t0, t1} : Set ℝ), F u v t ≤ V)
    {u v t : ℝ} (hui : u ∈ Icc u0 u1) (hvi : v ∈ Icc v0 v1) (hti : t ∈ Icc t0 t1) :
    F u v t ≤ V + KU * (u1 - u0) ^ 2 / 8 + KV * (v1 - v0) ^ 2 / 8 + KT * (t1 - t0) ^ 2 / 8 := by
  have stepT : ∀ u' ∈ Icc u0 u1, ∀ v' ∈ Icc v0 v1,
      F u' v' t ≤ max (F u' v' t0) (F u' v' t1) + KT * (t1 - t0) ^ 2 / 8 := by
    intro u' hu' v' hv'
    exact upper_1d_loc (f := fun s => F u' v' s) (f' := fun s => Ft u' v' s)
      (f'' := fun s => Ftt u' v' s) ht hKT (fun s hs => (dT u' hu' v' hv' s hs).1)
      (fun s hs => (dT u' hu' v' hv' s hs).2.1) (fun s hs => (dT u' hu' v' hv' s hs).2.2) hti
  have stepV : ∀ u' ∈ Icc u0 u1, ∀ t' ∈ Icc t0 t1,
      F u' v t' ≤ max (F u' v0 t') (F u' v1 t') + KV * (v1 - v0) ^ 2 / 8 := by
    intro u' hu' t' ht'
    exact upper_1d_loc (f := fun y => F u' y t') (f' := fun y => Fv u' y t')
      (f'' := fun y => Fvv u' y t') hv hKV (fun y hy => (dV u' hu' y hy t' ht').1)
      (fun y hy => (dV u' hu' y hy t' ht').2.1) (fun y hy => (dV u' hu' y hy t' ht').2.2) hvi
  have stepU : ∀ v' ∈ Icc v0 v1, ∀ t' ∈ Icc t0 t1,
      F u v' t' ≤ max (F u0 v' t') (F u1 v' t') + KU * (u1 - u0) ^ 2 / 8 := by
    intro v' hv' t' ht'
    exact upper_1d_loc (f := fun x => F x v' t') (f' := fun x => Fu x v' t')
      (f'' := fun x => Fuu x v' t') hu hKU (fun x hx => (dU x hx v' hv' t' ht').1)
      (fun x hx => (dU x hx v' hv' t' ht').2.1) (fun x hx => (dU x hx v' hv' t' ht').2.2) hui
  have mem0 : ∀ {x0 x1 : ℝ}, x0 ≤ x1 → x0 ∈ Icc x0 x1 := fun h => left_mem_Icc.mpr h
  have mem1 : ∀ {x0 x1 : ℝ}, x0 ≤ x1 → x1 ∈ Icc x0 x1 := fun h => right_mem_Icc.mpr h
  have corner : ∀ u' ∈ ({u0, u1} : Set ℝ), ∀ v' ∈ ({v0, v1} : Set ℝ),
      F u' v' t ≤ V + KT * (t1 - t0) ^ 2 / 8 := by
    intro u' hu' v' hv'
    have hui' : u' ∈ Icc u0 u1 := by rcases hu' with rfl | rfl <;> [exact mem0 hu; exact mem1 hu]
    have hvi' : v' ∈ Icc v0 v1 := by rcases hv' with rfl | rfl <;> [exact mem0 hv; exact mem1 hv]
    have := stepT u' hui' v' hvi'
    have c0 := hV u' hu' v' hv' t0 (by simp)
    have c1 := hV u' hu' v' hv' t1 (by simp)
    have : max (F u' v' t0) (F u' v' t1) ≤ V := max_le c0 c1
    linarith
  have edge : ∀ u' ∈ ({u0, u1} : Set ℝ),
      F u' v t ≤ V + KT * (t1 - t0) ^ 2 / 8 + KV * (v1 - v0) ^ 2 / 8 := by
    intro u' hu'
    have hui' : u' ∈ Icc u0 u1 := by rcases hu' with rfl | rfl <;> [exact mem0 hu; exact mem1 hu]
    have := stepV u' hui' t hti
    have c0 := corner u' hu' v0 (by simp)
    have c1 := corner u' hu' v1 (by simp)
    have : max (F u' v0 t) (F u' v1 t) ≤ V + KT * (t1 - t0) ^ 2 / 8 := max_le c0 c1
    linarith
  have := stepU v hvi t hti
  have c0 := edge u0 (by simp)
  have c1 := edge u1 (by simp)
  have : max (F u0 v t) (F u1 v t) ≤ V + KT * (t1 - t0) ^ 2 / 8 + KV * (v1 - v0) ^ 2 / 8 :=
    max_le c0 c1
  linarith

/-! ## Polynomials in `(u, v, t)` -/

structure UMono where
  c : ℚ
  a : ℕ
  b : ℕ
  e : ℕ
deriving DecidableEq

noncomputable def UMono.ev (m : UMono) (u v t : ℝ) : ℝ := (m.c : ℝ) * u ^ m.a * v ^ m.b * t ^ m.e
noncomputable def uev (P : List UMono) (u v t : ℝ) : ℝ := (P.map (fun m => m.ev u v t)).sum

def UMono.du (m : UMono) : UMono := ⟨m.c * m.a, m.a - 1, m.b, m.e⟩
def UMono.dv (m : UMono) : UMono := ⟨m.c * m.b, m.a, m.b - 1, m.e⟩
def UMono.dt (m : UMono) : UMono := ⟨m.c * m.e, m.a, m.b, m.e - 1⟩
def udu (P : List UMono) : List UMono := P.map UMono.du
def udv (P : List UMono) : List UMono := P.map UMono.dv
def udt (P : List UMono) : List UMono := P.map UMono.dt

theorem uev_nil (u v t : ℝ) : uev [] u v t = 0 := by simp [uev]
theorem uev_cons (m : UMono) (P : List UMono) (u v t : ℝ) :
    uev (m :: P) u v t = m.ev u v t + uev P u v t := by simp [uev]

theorem pow_hasDerivAt' (n : ℕ) (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  simpa using hasDerivAt_pow n x

theorem UMono.hasDerivAt_u (m : UMono) (u v t : ℝ) :
    HasDerivAt (fun x => m.ev x v t) (m.du.ev u v t) u := by
  have h := (((pow_hasDerivAt' m.a u).const_mul (m.c : ℝ)).mul_const (v ^ m.b)).mul_const (t ^ m.e)
  refine h.congr_deriv ?_
  simp only [UMono.du, UMono.ev]; push_cast; ring

theorem UMono.hasDerivAt_v (m : UMono) (u v t : ℝ) :
    HasDerivAt (fun y => m.ev u y t) (m.dv.ev u v t) v := by
  have h := (((pow_hasDerivAt' m.b v).const_mul ((m.c : ℝ) * u ^ m.a))).mul_const (t ^ m.e)
  refine h.congr_deriv ?_
  simp only [UMono.dv, UMono.ev]; push_cast; ring

theorem UMono.hasDerivAt_t (m : UMono) (u v t : ℝ) :
    HasDerivAt (fun s => m.ev u v s) (m.dt.ev u v t) t := by
  have h := (pow_hasDerivAt' m.e t).const_mul ((m.c : ℝ) * u ^ m.a * v ^ m.b)
  refine h.congr_deriv ?_
  simp only [UMono.dt, UMono.ev]; push_cast; ring

theorem uev_hasDerivAt_u (P : List UMono) (u v t : ℝ) :
    HasDerivAt (fun x => uev P x v t) (uev (udu P) u v t) u := by
  induction P with
  | nil => simpa [uev, udu] using hasDerivAt_const u (0 : ℝ)
  | cons m P ih =>
    have := (m.hasDerivAt_u u v t).add ih
    simpa [uev_cons, udu] using this

theorem uev_hasDerivAt_v (P : List UMono) (u v t : ℝ) :
    HasDerivAt (fun y => uev P u y t) (uev (udv P) u v t) v := by
  induction P with
  | nil => simpa [uev, udv] using hasDerivAt_const v (0 : ℝ)
  | cons m P ih =>
    have := (m.hasDerivAt_v u v t).add ih
    simpa [uev_cons, udv] using this

theorem uev_hasDerivAt_t (P : List UMono) (u v t : ℝ) :
    HasDerivAt (fun s => uev P u v s) (uev (udt P) u v t) t := by
  induction P with
  | nil => simpa [uev, udt] using hasDerivAt_const t (0 : ℝ)
  | cons m P ih =>
    have := (m.hasDerivAt_t u v t).add ih
    simpa [uev_cons, udt] using this

/-! ## The face angle and its derivatives -/

noncomputable def Dg (u v t : ℝ) : ℝ := 1 - u ^ 2 - v ^ 2 - t ^ 2 + 2 * u * v * t
noncomputable def gam (u v t : ℝ) : ℝ := Real.arccos ((t - u * v) / √((1 - u ^ 2) * (1 - v ^ 2)))
noncomputable def gamA (u v t : ℝ) : ℝ := π / 2 - Real.arctan ((t - u * v) / √(Dg u v t))

theorem Dg_symm (u v t : ℝ) : Dg u v t = Dg v u t := by unfold Dg; ring
theorem gamA_symm (u v t : ℝ) : gamA u v t = gamA v u t := by unfold gamA; rw [Dg_symm, mul_comm u v]

theorem gam_eq_gamA {u v t : ℝ} (hu : u ^ 2 < 1) (hv : v ^ 2 < 1) (hD : 0 < Dg u v t) :
    gam u v t = gamA u v t := by
  unfold gam gamA
  have hg : 0 < (1 - u ^ 2) * (1 - v ^ 2) := mul_pos (by linarith) (by linarith)
  set S := √((1 - u ^ 2) * (1 - v ^ 2)) with hSdef
  have hS : 0 < S := Real.sqrt_pos.mpr hg
  have hS2 : S ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := Real.sq_sqrt hg.le
  have hw : 1 - ((t - u * v) / S) ^ 2 = Dg u v t / S ^ 2 := by
    have hg' : (1 - u ^ 2) * (1 - v ^ 2) ≠ 0 := hg.ne'
    rw [div_pow, hS2, eq_div_iff hg', sub_mul, div_mul_cancel₀ _ hg']
    unfold Dg; ring
  have hlt : ((t - u * v) / S) ^ 2 < 1 ^ 2 := by
    have : 0 < Dg u v t / S ^ 2 := by positivity
    rw [one_pow]; linarith
  have hab := abs_lt_of_sq_lt_sq' hlt zero_le_one
  have hmem : (t - u * v) / S ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hab.1, hab.2⟩
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_eq_arctan hmem, hw,
    Real.sqrt_div hD.le, Real.sqrt_sq hS.le]
  have hb : 0 < √(Dg u v t) := Real.sqrt_pos.mpr hD
  congr 2
  field_simp

theorem Dg_hasDerivAt_t (u v t : ℝ) : HasDerivAt (fun s => Dg u v s) (2 * u * v - 2 * t) t := by
  have h := ((((hasDerivAt_id t).mul (hasDerivAt_id t)).neg).add
    ((hasDerivAt_id t).const_mul (2 * u * v))).const_add (1 - u ^ 2 - v ^ 2)
  have e : (fun s => Dg u v s) =
      (fun s => 1 - u ^ 2 - v ^ 2 + (-(id s * id s) + 2 * u * v * id s)) := by
    funext s; simp only [Dg, id]; ring
  rw [e]
  exact h.congr_deriv (by simp only [id]; ring)

theorem Dg_hasDerivAt_u (u v t : ℝ) : HasDerivAt (fun x => Dg x v t) (2 * v * t - 2 * u) u := by
  have h := ((((hasDerivAt_id u).mul (hasDerivAt_id u)).neg).add
    ((hasDerivAt_id u).const_mul (2 * v * t))).const_add (1 - v ^ 2 - t ^ 2)
  have e : (fun x => Dg x v t) =
      (fun x => 1 - v ^ 2 - t ^ 2 + (-(id x * id x) + 2 * v * t * id x)) := by
    funext x; simp only [Dg, id]; ring
  rw [e]
  exact h.congr_deriv (by simp only [id]; ring)

/-- First `t`-derivative of the angle: `-1/√D`. -/
noncomputable def gT (u v t : ℝ) : ℝ := -1 / √(Dg u v t)
/-- Second `t`-derivative: `(uv - t)/(D √D)`. -/
noncomputable def gTT (u v t : ℝ) : ℝ := (u * v - t) / (Dg u v t * √(Dg u v t))
/-- First `u`-derivative: `(v - u t)/((1-u²) √D)`. -/
noncomputable def gU (u v t : ℝ) : ℝ := (v - u * t) / ((1 - u ^ 2) * √(Dg u v t))
noncomputable def Nuu (u v t : ℝ) : ℝ :=
  -t * (1 - u ^ 2) * Dg u v t + 2 * u * (v - u * t) * Dg u v t + (v - u * t) * (u - v * t) * (1 - u ^ 2)
/-- Second `u`-derivative: `Nuu/((1-u²)² D √D)`. -/
noncomputable def gUU (u v t : ℝ) : ℝ := Nuu u v t / ((1 - u ^ 2) ^ 2 * (Dg u v t * √(Dg u v t)))

theorem gamA_hasDerivAt_t {u v t : ℝ} (hD : 0 < Dg u v t) :
    HasDerivAt (fun s => gamA u v s) (gT u v t) t := by
  have hb := (Dg_hasDerivAt_t u v t).sqrt hD.ne'
  have hbne : √(Dg u v t) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hx := ((hasDerivAt_id t).sub_const (u * v)).div hb hbne
  have h := (hasDerivAt_const t (π / 2)).sub hx.arctan
  refine h.congr_deriv ?_
  have hb0 : 0 < √(Dg u v t) := Real.sqrt_pos.mpr hD
  simp only [gT, Pi.div_apply, id]
  generalize √(Dg u v t) = b at hb0 hbne ⊢
  have hq : b ^ 2 + (t - u * v) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem gT_hasDerivAt_t {u v t : ℝ} (hD : 0 < Dg u v t) :
    HasDerivAt (fun s => gT u v s) (gTT u v t) t := by
  have hb := (Dg_hasDerivAt_t u v t).sqrt hD.ne'
  have hbne : √(Dg u v t) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have h := (hasDerivAt_const t (-1 : ℝ)).div hb hbne
  refine h.congr_deriv ?_
  have hb0 : 0 < √(Dg u v t) := Real.sqrt_pos.mpr hD
  have hb2 : √(Dg u v t) ^ 2 = Dg u v t := Real.sq_sqrt hD.le
  simp only [gTT]
  generalize √(Dg u v t) = b at hb0 hbne hb2 ⊢
  rw [← hb2]
  field_simp
  ring

theorem gamA_hasDerivAt_u {u v t : ℝ} (hu : u ^ 2 < 1) (hv : v ^ 2 < 1) (hD : 0 < Dg u v t) :
    HasDerivAt (fun x => gamA x v t) (gU u v t) u := by
  have hb := (Dg_hasDerivAt_u u v t).sqrt hD.ne'
  have hbne : √(Dg u v t) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hN : HasDerivAt (fun x => t - x * v) (-v) u := by
    simpa using ((hasDerivAt_id u).mul_const v).const_sub t
  have hx := hN.div hb hbne
  have h := (hasDerivAt_const u (π / 2)).sub hx.arctan
  refine h.congr_deriv ?_
  have hb0 : 0 < √(Dg u v t) := Real.sqrt_pos.mpr hD
  have hb2 : √(Dg u v t) ^ 2 = Dg u v t := Real.sq_sqrt hD.le
  have hq : (1 - u ^ 2) ≠ 0 := ne_of_gt (by linarith)
  have hr : (1 - v ^ 2) ≠ 0 := ne_of_gt (by linarith)
  simp only [gU, Pi.div_apply]
  generalize √(Dg u v t) = b at hb0 hbne hb2 ⊢
  have hs : b ^ 2 + (t - u * v) ^ 2 ≠ 0 := by positivity
  have step : (v - u * t) / ((1 - u ^ 2) * b) =
      (v * b ^ 2 + (t - u * v) * (v * t - u)) / (b * (b ^ 2 + (t - u * v) ^ 2)) := by
    rw [hb2]
    have hS : Dg u v t + (t - u * v) ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := by unfold Dg; ring
    have hv' : v * Dg u v t + (t - u * v) * (v * t - u) = (v - u * t) * (1 - v ^ 2) := by
      unfold Dg; ring
    rw [hS, hv', div_eq_div_iff (mul_ne_zero hq hbne) (mul_ne_zero hbne (mul_ne_zero hq hr))]
    ring
  rw [step]
  field_simp
  ring

theorem gU_hasDerivAt_u {u v t : ℝ} (hu : u ^ 2 < 1) (hD : 0 < Dg u v t) :
    HasDerivAt (fun x => gU x v t) (gUU u v t) u := by
  have hb := (Dg_hasDerivAt_u u v t).sqrt hD.ne'
  have hq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * u)) u := by
    simpa using ((pow_hasDerivAt' 2 u).const_sub 1)
  have hden := hq.mul hb
  have hN : HasDerivAt (fun x => v - x * t) (-t) u := by
    simpa using ((hasDerivAt_id u).mul_const t).const_sub v
  have hq0 : (1 - u ^ 2) ≠ 0 := ne_of_gt (by linarith)
  have hbne : √(Dg u v t) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have h := hN.div hden (mul_ne_zero hq0 hbne)
  refine h.congr_deriv ?_
  have hb0 : 0 < √(Dg u v t) := Real.sqrt_pos.mpr hD
  have hb2 : √(Dg u v t) ^ 2 = Dg u v t := Real.sq_sqrt hD.le
  simp only [gUU, Nuu, Pi.mul_apply]
  generalize √(Dg u v t) = b at hb0 hbne hb2 ⊢
  rw [← hb2]
  field_simp
  ring

/-- Mean-value lower bound. -/
theorem mv_lower {f f' : ℝ → ℝ} {a b c x M : ℝ} (hf : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y)
    (hM : ∀ y ∈ Icc a b, |f' y| ≤ M) (hc : c ∈ Icc a b) (hx : x ∈ Icc a b) :
    f c - M * |x - c| ≤ f x := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Icc a b)
    (fun y hy => (hf y hy).hasDerivWithinAt) (fun y hy => by rw [Real.norm_eq_abs]; exact hM y hy)
    (convex_Icc a b) hc hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have := neg_abs_le (f x - f c)
  linarith

end Thomson.Angle7


/-! # Degree 7, part B: integer evaluation of `(u,v,t)` polynomials on columns -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

structure ZU where
  lo : ℤ
  hi : ℤ
  a : ℕ
  b : ℕ
  e : ℕ
deriving DecidableEq

def toZU (m : UMono) : ZU := ⟨⌊m.c * SC⌋, ⌈m.c * SC⌉, m.a, m.b, m.e⟩

def ZU.ivUV (z : ZU) (TU TV : List ZI) : ZI := ((ZI.mk z.lo z.hi).mul (zg TU z.a)).mul (zg TV z.b)

def colE (Z : List ZU) (TU TV : List ZI) (e : ℕ) : ZI :=
  (Z.filter (fun z => z.e == e)).foldr (fun z acc => (z.ivUV TU TV).add acc) ⟨0, 0⟩

def colC (Z : List ZU) (TU TV : List ZI) : List ZI := (List.range 9).map (colE Z TU TV)

def tEvalN (C TT : List ZI) : ℕ → ZI
  | 0 => ⟨0, 0⟩
  | n + 1 => (tEvalN C TT n).add ((zg C n).mul (zg TT n))

def tEval (C TT : List ZI) : ZI := tEvalN C TT 9

def expOK (P : List UMono) : Bool := P.all (fun m => m.a < 9 && m.b < 9 && m.e < 9)

noncomputable def rcol (P : List UMono) (e : ℕ) (u v : ℝ) : ℝ :=
  ((P.filter (fun m => m.e == e)).map (fun m => (m.c : ℝ) * u ^ m.a * v ^ m.b)).sum

theorem expOK_iff {P : List UMono} (h : expOK P = true) : ∀ m ∈ P, m.a < 9 ∧ m.b < 9 ∧ m.e < 9 := by
  intro m hm
  have := List.all_eq_true.mp h m hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem toZU_mem (m : UMono) : (ZI.mk (toZU m).lo (toZU m).hi).mem (m.c : ℝ) :=
  ofQ_mem (lo := m.c) (hi := m.c) le_rfl le_rfl

theorem rcol_nil (e : ℕ) (u v : ℝ) : rcol [] e u v = 0 := by simp [rcol]

theorem rcol_cons (m : UMono) (P : List UMono) (e : ℕ) (u v : ℝ) :
    rcol (m :: P) e u v = (if m.e = e then (m.c : ℝ) * u ^ m.a * v ^ m.b else 0) + rcol P e u v := by
  unfold rcol
  by_cases h : m.e = e <;> simp [List.filter_cons, h]

theorem uev_eq_sum (P : List UMono) (hP : ∀ m ∈ P, m.e < 9) (u v t : ℝ) :
    uev P u v t = ∑ e ∈ Finset.range 9, rcol P e u v * t ^ e := by
  induction P with
  | nil => simp [uev, rcol_nil]
  | cons m P ih =>
    have hm : m.e < 9 := hP m (by simp)
    have ih' := ih (fun m' hm' => hP m' (by simp [hm']))
    rw [uev_cons, ih']
    have hr : ∀ e ∈ Finset.range 9, rcol (m :: P) e u v * t ^ e =
        (if m.e = e then (m.c : ℝ) * u ^ m.a * v ^ m.b * t ^ e else 0) + rcol P e u v * t ^ e := by
      intro e _
      rw [rcol_cons, add_mul, ite_mul, zero_mul]
    rw [Finset.sum_congr rfl hr, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hm, UMono.ev]

theorem colE_mem {P : List UMono} (hP : ∀ m ∈ P, m.a < 9 ∧ m.b < 9 ∧ m.e < 9) {U V : ZI} {u v : ℝ}
    (hu : U.mem u) (hv : V.mem v) (e : ℕ) :
    (colE (P.map toZU) (zpw U 9) (zpw V 9) e).mem (rcol P e u v) := by
  induction P with
  | nil => simp [colE, rcol_nil, ZI.mem]
  | cons m P ih =>
    have hm := hP m (by simp)
    have ih' := ih (fun m' hm' => hP m' (by simp [hm']))
    rw [rcol_cons]
    by_cases h : m.e = e
    · have e1 : colE ((m :: P).map toZU) (zpw U 9) (zpw V 9) e =
          ((toZU m).ivUV (zpw U 9) (zpw V 9)).add (colE (P.map toZU) (zpw U 9) (zpw V 9) e) := by
        simp [colE, List.filter_cons, toZU, h]
      rw [e1, if_pos h]
      apply ZI.add_mem _ ih'
      exact ZI.mul_mem (ZI.mul_mem (toZU_mem m) (zpw_mem hu hm.1)) (zpw_mem hv hm.2.1)
    · have e1 : colE ((m :: P).map toZU) (zpw U 9) (zpw V 9) e = colE (P.map toZU) (zpw U 9) (zpw V 9) e := by
        simp [colE, List.filter_cons, toZU, h]
      rw [e1, if_neg h, zero_add]
      exact ih'

theorem zg_colC (Z : List ZU) (TU TV : List ZI) {e : ℕ} (he : e < 9) :
    zg (colC Z TU TV) e = colE Z TU TV e := by
  interval_cases e <;> rfl

theorem tEvalN_mem {C TT : List ZI} {f : ℕ → ℝ} {t : ℝ} (hC : ∀ e < 9, (zg C e).mem (f e))
    (hT : ∀ e < 9, (zg TT e).mem (t ^ e)) : ∀ n ≤ 9, (tEvalN C TT n).mem (∑ e ∈ Finset.range n, f e * t ^ e) := by
  intro n
  induction n with
  | zero => intro _; simp [tEvalN, ZI.mem]
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ]
    exact ZI.add_mem (ih (by omega)) (ZI.mul_mem (hC n (by omega)) (hT n (by omega)))

/-- Column evaluation encloses the polynomial. -/
theorem col_mem {P : List UMono} (hP : expOK P = true) {U V T : ZI} {u v t : ℝ}
    (hu : U.mem u) (hv : V.mem v) (ht : T.mem t) :
    (tEval (colC (P.map toZU) (zpw U 9) (zpw V 9)) (zpw T 9)).mem (uev P u v t) := by
  have hP' := expOK_iff hP
  rw [uev_eq_sum P (fun m hm => (hP' m hm).2.2)]
  exact tEvalN_mem (f := fun e => rcol P e u v)
    (fun e he => by rw [zg_colC _ _ _ he]; exact colE_mem hP' hu hv e)
    (fun e he => zpw_mem ht he) 9 le_rfl

theorem col_mem' {P : List UMono} {Z : List ZU} (hZ : Z = P.map toZU) (hP : expOK P = true)
    {U V T : ZI} {u v t : ℝ} (hu : U.mem u) (hv : V.mem v) (ht : T.mem t) :
    (tEval (colC Z (zpw U 9) (zpw V 9)) (zpw T 9)).mem (uev P u v t) := by
  rw [hZ]; exact col_mem hP hu hv ht

/-! ## Square roots and upper quotients -/

def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, n, x => if (x + n / x) / 2 < x then isqrtAux k n ((x + n / x) / 2) else x

def isqrt (n : ℕ) : ℕ := if n = 0 then 0 else isqrtAux 200 n n

def sqrtZ (D : ZI) : ZI := ⟨(isqrt (D.lo * SC).toNat : ℤ), (isqrt (D.hi * SC).toNat : ℤ) + 1⟩

def sqrtOK (D : ZI) : Bool :=
  decide (0 < D.lo) && decide (0 < (sqrtZ D).lo) && decide ((sqrtZ D).lo * (sqrtZ D).lo ≤ D.lo * SC) &&
    decide (D.hi * SC ≤ (sqrtZ D).hi * (sqrtZ D).hi)

theorem sqrtZ_mem {D : ZI} {x : ℝ} (hok : sqrtOK D = true) (hx : D.mem x) :
    (sqrtZ D).mem (√x) ∧ 0 < (sqrtZ D).lo ∧ 0 < x := by
  simp only [sqrtOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hok
  obtain ⟨hx1, hx2⟩ := hx
  have hS := SC_pos
  have hhi0 : (0 : ℤ) ≤ (sqrtZ D).hi := by simp only [sqrtZ]; positivity
  set s := (sqrtZ D).lo
  set s' := (sqrtZ D).hi
  have hD0 : (0 : ℝ) < D.lo := by exact_mod_cast h0
  have hxpos : 0 < x := by
    by_contra hneg; push_neg at hneg
    have : x * SC ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hS.le
    linarith
  have h2' : (s : ℝ) * s ≤ D.lo * SC := by exact_mod_cast h2
  have h3' : (D.hi : ℝ) * SC ≤ s' * s' := by exact_mod_cast h3
  have hs'0 : (0 : ℝ) ≤ s' := by exact_mod_cast hhi0
  have hsq : √(x * SC * SC) = √x * SC := by
    rw [mul_assoc, Real.sqrt_mul hxpos.le, Real.sqrt_mul_self hS.le]
  refine ⟨⟨?_, ?_⟩, h1, hxpos⟩
  · rw [← hsq]
    have hle : (s : ℝ) ^ 2 ≤ x * SC * SC := by
      have := mul_le_mul_of_nonneg_right hx1 hS.le
      nlinarith
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hle)
  · rw [← hsq]
    have hle : x * SC * SC ≤ (s' : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hx2 hS.le
      nlinarith
    calc √(x * SC * SC) ≤ √((s' : ℝ) ^ 2) := Real.sqrt_le_sqrt hle
      _ = s' := Real.sqrt_sq hs'0

def cdivZ (a b : ℤ) : ℤ := -((-a) / b)

theorem le_cdivZ (a b : ℤ) (hb : 0 < b) : (a : ℝ) ≤ (cdivZ a b : ℝ) * b := by
  have h := Int.ediv_mul_le (-a) (ne_of_gt hb)
  have : (((-a) / b * b : ℤ) : ℝ) ≤ ((-a : ℤ) : ℝ) := by exact_mod_cast h
  simp only [cdivZ, Int.cast_neg, Int.cast_mul] at this ⊢
  push_cast at this; linarith

/-- Upper bound (scaled by `SC`) of a quotient `n/d` with `d > 0`. -/
def divUp (N Dn : ZI) : ℤ := if 0 ≤ N.hi then cdivZ (N.hi * SC) Dn.lo else cdivZ (N.hi * SC) Dn.hi

theorem divUp_le {N Dn : ZI} {n d : ℝ} (hN : N.mem n) (hD : Dn.mem d) (hpos : 0 < Dn.lo) :
    n / d * SC ≤ divUp N Dn := by
  have hS := SC_pos
  have hS0 : (SC : ℝ) ≠ 0 := hS.ne'
  have hSz : (0 : ℤ) < SC := by unfold SC; positivity
  obtain ⟨hn1, hn2⟩ := hN
  obtain ⟨hd1, hd2⟩ := hD
  have hl : (0 : ℝ) < Dn.lo := by exact_mod_cast hpos
  have hD' : 0 < d * SC := lt_of_lt_of_le hl hd1
  have key : n / d * SC = n * SC * SC / (d * SC) := by
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hS0]
  rw [key, div_le_iff₀ hD']
  have hnn : n * SC * SC ≤ N.hi * SC := mul_le_mul_of_nonneg_right hn2 hS.le
  unfold divUp
  split_ifs with h
  · have hc := le_cdivZ (N.hi * SC) Dn.lo hpos
    push_cast at hc
    set q := cdivZ (N.hi * SC) Dn.lo
    have hNh : (0 : ℝ) ≤ N.hi := by exact_mod_cast h
    have hq : (0 : ℝ) ≤ q := by
      by_contra hneg; push_neg at hneg
      have : (q : ℝ) * Dn.lo < 0 := mul_neg_of_neg_of_pos hneg hl
      nlinarith
    have := mul_le_mul_of_nonneg_left hd1 hq
    linarith
  · have hdh0 : (0 : ℝ) < Dn.hi := by linarith
    have hdh : 0 < Dn.hi := by exact_mod_cast hdh0
    have hc := le_cdivZ (N.hi * SC) Dn.hi hdh
    push_cast at hc
    have hq0 : cdivZ (N.hi * SC) Dn.hi ≤ 0 := by
      push_neg at h
      have h1 : 0 ≤ -(N.hi * SC) := by nlinarith
      have := Int.ediv_nonneg h1 hdh.le
      simp only [cdivZ]; linarith
    have hq0' : (cdivZ (N.hi * SC) Dn.hi : ℝ) ≤ 0 := by exact_mod_cast hq0
    have := mul_le_mul_of_nonpos_left hd2 hq0'
    linarith

def absM (I : ZI) : ℤ := max (-I.lo) I.hi

theorem absM_bound {I : ZI} {x : ℝ} (h : I.mem x) : |x| * SC ≤ absM I := by
  obtain ⟨h1, h2⟩ := h
  have hS := SC_pos
  have a1 : (-(I.lo : ℝ)) ≤ (absM I : ℝ) := by unfold absM; push_cast; exact le_max_left _ _
  have a2 : (I.hi : ℝ) ≤ (absM I : ℝ) := by unfold absM; push_cast; exact le_max_right _ _
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;> nlinarith

end Thomson.Angle7


/-! # Degree 7, part C: the cell check and its soundness -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

def nz (Q : List UMono) : List UMono := Q.filter (fun m => m.c != 0)

theorem uev_nz (Q : List UMono) (u v t : ℝ) : uev (nz Q) u v t = uev Q u v t := by
  induction Q with
  | nil => rfl
  | cons m Q ih =>
    by_cases h : m.c = 0
    · have e1 : nz (m :: Q) = nz Q := by simp [nz, List.filter_cons, h]
      rw [e1, ih, uev_cons]; simp [UMono.ev, h]
    · have e1 : nz (m :: Q) = m :: nz Q := by simp [nz, List.filter_cons, h]
      rw [e1, uev_cons, uev_cons, ih]

theorem nz_hasDerivAt_u (Q : List UMono) (u v t : ℝ) :
    HasDerivAt (fun x => uev Q x v t) (uev (nz (udu Q)) u v t) u := by
  rw [uev_nz]; exact uev_hasDerivAt_u Q u v t
theorem nz_hasDerivAt_v (Q : List UMono) (u v t : ℝ) :
    HasDerivAt (fun y => uev Q u y t) (uev (nz (udv Q)) u v t) v := by
  rw [uev_nz]; exact uev_hasDerivAt_v Q u v t
theorem nz_hasDerivAt_t (Q : List UMono) (u v t : ℝ) :
    HasDerivAt (fun s => uev Q u v s) (uev (nz (udt Q)) u v t) t := by
  rw [uev_nz]; exact uev_hasDerivAt_t Q u v t

/-! ## Real-valued cell bound -/

/-- Three-step mean value lower bound inside a box. -/
theorem mv3 (f fu fv ft : ℝ → ℝ → ℝ → ℝ) {u0 u1 v0 v1 t0 t1 Mu Mv Mt : ℝ}
    (du : ∀ x y z, HasDerivAt (fun x => f x y z) (fu x y z) x)
    (dv : ∀ x y z, HasDerivAt (fun y => f x y z) (fv x y z) y)
    (dt : ∀ x y z, HasDerivAt (fun z => f x y z) (ft x y z) z)
    (bu : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1, |fu x y z| ≤ Mu)
    (bv : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1, |fv x y z| ≤ Mv)
    (bt : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1, |ft x y z| ≤ Mt)
    {cu cv ct u v t : ℝ} (hcu : cu ∈ Icc u0 u1) (hcv : cv ∈ Icc v0 v1) (hct : ct ∈ Icc t0 t1)
    (hu : u ∈ Icc u0 u1) (hv : v ∈ Icc v0 v1) (ht : t ∈ Icc t0 t1) :
    f cu cv ct - Mu * |u - cu| - Mv * |v - cv| - Mt * |t - ct| ≤ f u v t := by
  have s1 := mv_lower (f := fun x => f x v t) (f' := fun x => fu x v t) (fun x _ => du x v t)
    (fun x hx => bu x hx v hv t ht) hcu hu
  have s2 := mv_lower (f := fun y => f cu y t) (f' := fun y => fv cu y t) (fun y _ => dv cu y t)
    (fun y hy => bv cu hcu y hy t ht) hcv hv
  have s3 := mv_lower (f := fun z => f cu cv z) (f' := fun z => ft cu cv z) (fun z _ => dt cu cv z)
    (fun z hz => bt cu hcu cv hcv z hz) hct ht
  simp only at s1 s2 s3
  linarith

/-- The function bounded by the degree-7 certificate (with the `arctan` form of the angle). -/
noncomputable def F7 (P : List UMono) (u v t : ℝ) : ℝ := uev P u v t - gamA u v t

theorem cell_real (P : List UMono) {u0 u1 v0 v1 t0 t1 E KU KV KT HI : ℝ}
    (hu : u0 ≤ u1) (hv : v0 ≤ v1) (ht : t0 ≤ t1) (hKU : 0 ≤ KU) (hKV : 0 ≤ KV) (hKT : 0 ≤ KT)
    (hdom : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1, x ^ 2 < 1 ∧ y ^ 2 < 1 ∧ 0 < Dg x y z)
    (kU : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1,
      -KU ≤ uev (nz (udu (nz (udu P)))) x y z - gUU x y z)
    (kV : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1,
      -KV ≤ uev (nz (udv (nz (udv P)))) x y z - gUU y x z)
    (kT : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1,
      -KT ≤ uev (nz (udt (nz (udt P)))) x y z - gTT x y z)
    (hc : ∀ x ∈ ({u0, u1} : Set ℝ), ∀ y ∈ ({v0, v1} : Set ℝ), ∀ z ∈ ({t0, t1} : Set ℝ), F7 P x y z ≤ E)
    (hfin : E + KU * (u1 - u0) ^ 2 / 8 + KV * (v1 - v0) ^ 2 / 8 + KT * (t1 - t0) ^ 2 / 8 ≤ HI)
    {u v t : ℝ} (hui : u ∈ Icc u0 u1) (hvi : v ∈ Icc v0 v1) (hti : t ∈ Icc t0 t1) :
    F7 P u v t ≤ HI := by
  have := cell_bound_gen (F7 P)
    (fun x y z => uev (nz (udu P)) x y z - gU x y z)
    (fun x y z => uev (nz (udu (nz (udu P)))) x y z - gUU x y z)
    (fun x y z => uev (nz (udv P)) x y z - gU y x z)
    (fun x y z => uev (nz (udv (nz (udv P)))) x y z - gUU y x z)
    (fun x y z => uev (nz (udt P)) x y z - gT x y z)
    (fun x y z => uev (nz (udt (nz (udt P)))) x y z - gTT x y z)
    hu hv ht hKU hKV hKT
    (fun x hx y hy z hz => by
      obtain ⟨h1, h2, h3⟩ := hdom x hx y hy z hz
      exact ⟨(nz_hasDerivAt_u P x y z).sub (gamA_hasDerivAt_u h1 h2 h3),
        (nz_hasDerivAt_u (nz (udu P)) x y z).sub (gU_hasDerivAt_u h1 h3), kU x hx y hy z hz⟩)
    (fun x hx y hy z hz => by
      obtain ⟨h1, h2, h3⟩ := hdom x hx y hy z hz
      have h3' : 0 < Dg y x z := by rw [Dg_symm]; exact h3
      have e1 : (fun w => F7 P x w z) = (fun w => uev P x w z - gamA w x z) := by
        funext w; simp only [F7]; rw [gamA_symm]
      refine ⟨?_, ?_, kV x hx y hy z hz⟩
      · rw [e1]; exact (nz_hasDerivAt_v P x y z).sub (gamA_hasDerivAt_u h2 h1 h3')
      · exact (nz_hasDerivAt_v (nz (udv P)) x y z).sub (gU_hasDerivAt_u h2 h3'))
    (fun x hx y hy z hz => by
      obtain ⟨h1, h2, h3⟩ := hdom x hx y hy z hz
      exact ⟨(nz_hasDerivAt_t P x y z).sub (gamA_hasDerivAt_t h3),
        (nz_hasDerivAt_t (nz (udt P)) x y z).sub (gT_hasDerivAt_t h3), kT x hx y hy z hz⟩)
    hc hui hvi hti
  linarith

end Thomson.Angle7


/-! # Degree 7, data: certificate polynomial, column polynomials, grid, angle certificates -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

/-- The degree-7 angle-row polynomial in `(u, v, t)` (exact; from the Chebyshev fit `fit7.json`). -/
def P7 : List UMono := [
  ⟨(176608343482184737905625986490398826485650866974879625248903139253443648288314972142170441370852122625545247125773985994893943776905513457378014324607 / 112458043176586214578524800976175265423614077699745063548877055402614809113485303966794977204713717857730533383175360550265675161245976579899687698432 : ℚ), 0, 0, 0⟩,
  ⟨(-1563514347025930491767137823586274472954142133505655640159483904017429034967337178028961651510589559181399206549710987482039151884907 / 1560668860486699929514609066718778615840053060333862171972189250604629144801378858958759393636885307834063127174419890328761417203712 : ℚ), 0, 0, 1⟩,
  ⟨(190086232255637960306706212319212104213364302654957587783662005787400403196931472278919613462667718450283727188124008932442112 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 0, 2⟩,
  ⟨(-1876571549093739631303197395240013924226023311782727519951213002843611844996719187527327140157954625832689864612895048893202432 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 0, 3⟩,
  ⟨(-1653181335356764646806510611799016684759005604787770731325857828546024662427775334119456552784897887611945339419379664339075072 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 0, 4⟩,
  ⟨(-516290408023124708552632278041002349461636760972513691306295078526387827517101156670058606708093012969016424878000864069943296 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 0, 5⟩,
  ⟨(3548693045411313949501412312077059295768258967226265537532214408983833497170660263016174100068783483143285925080937846617931776 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 0, 6⟩,
  ⟨(-1163334606702065976677228397983079153664288508655895713799830087812056818488008203269965088738974478126099548029712268745768960 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 0, 7⟩,
  ⟨(-2452046730236248722791025970264402702966048939213408438726041184772727104157707359390962971700096143612733704089291797794127872 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 0, 8⟩,
  ⟨(152837635629834618503235554449401231534875097216348492869458646161498817166066838198533797508239428231132504579250761298618455369 / 780334430243349964757304533359389307920026530166931085986094625302314572400689429479379696818442653917031563587209945164380708601856 : ℚ), 0, 1, 0⟩,
  ⟨(66594768358787049268209611905838702305407405418959426315747966446181876267671039931207764695350521863845878614738912445202432 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 1, 1⟩,
  ⟨(126041649395700461303935466158084929963678321260748598172150718776670400514917888356368292755541841653752408643800815158427648 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 1, 2⟩,
  ⟨(-363529522571968366507327201913712166907114628449821044919472642853380276547757297202367422437128262376397490973474452924268544 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 1, 3⟩,
  ⟨(-696729123508226902343846670911104288401529966748256870403781056549240751412256881677220390977752489529615322652110067651837952 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 1, 4⟩,
  ⟨(-1007127004717689554073932609340476795179807099296708906849892283394443932932682882463097659618667701355750920015899169745010688 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 1, 5⟩,
  ⟨(810163490512443784496637800513384347936232485846059749406289908548727876478298757662778006397526011365785057805981202071420928 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 1, 6⟩,
  ⟨(3026373603540947120913746755856761291377792605736311900889822949160284709404750569654932413615679591172692329055837420599115776 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 1, 7⟩,
  ⟨(148773500872312773618774281012420630936175763259960163149320067270938648207123742492083321694076454051331200610389709176176640 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 2, 0⟩,
  ⟨(-5340671933467372413688248442036659086489528927555050166119453097579897445258694871276290394888680506686234988911611784258912256 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 2, 1⟩,
  ⟨(-3539543556339199683229011838360438947674103830774394356447601000630812288455091715784349983575467316269918930014973373892788224 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 2, 2⟩,
  ⟨(-5459481725972976551438584562162589466657194145045420259399585236225605442412739832998807987500047321198296758609544377620496384 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 2, 3⟩,
  ⟨(21946565019261258969719952389531906064797277303105322671660161949730652830895233008612582576880111690134057582099171574586277888 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 2, 4⟩,
  ⟨(-6931913334387851460588368358857361663098622705624633989162411317447420249732670446595008534932114528383857327070722666841243648 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 2, 5⟩,
  ⟨(-25840493140916541462277090207486535978498950105000981555478229428672056307240498929381729079409847836380389062716003886768848896 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 2, 6⟩,
  ⟨(-11200166723203318695954693812288376631588021273747966239749923709367293022734504617454680264209249195730713028498346758635520 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 3, 0⟩,
  ⟨(-2225557698843021010602335554731633648683024467665990629668544058204747772238332225286621517775694852559198765885907736123670528 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 3, 1⟩,
  ⟨(-434578623913183055983898816030888845145754297407163420025037768479225532677587326176018727833858581881418767875295445140897792 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 3, 2⟩,
  ⟨(12940182328212012560184145548139345700657991585905403106390306629085970322817584621132020546000615151177018806916476324030709760 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 3, 3⟩,
  ⟨(-9014496150398098782707318438491305597559701351354394649852195395370582819270783437171610792910450691057640052370765997615874048 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 3, 4⟩,
  ⟨(4241752075507054690047206498544350431886985970334647103061939015644664884838487483257817403081221519255804975816244538726416384 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 3, 5⟩,
  ⟨(-631648438158020995777059771445077894291528936970195301132257346735640712328467976871157078108898370516637075075846196191821824 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 4, 0⟩,
  ⟨(-8983888977110976378429285862601745217417561176049436625293027288252188491966094453572874706093449764360983761396835318061072384 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 4, 1⟩,
  ⟨(8107877102585665033919631276172302539315218772138037482805870355044200639478911433381925546084724239102890409295864430791229440 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 4, 2⟩,
  ⟨(-1495813386751478036711666188763955370521643045906851235393953928176995459736943207498377791979726088489035220262354705411211264 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 4, 3⟩,
  ⟨(-15597705875047338903077369051086196954290964745757601422505497347141719672227210738874096492999426942457451684122452055732256768 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 4, 4⟩,
  ⟨(-693921484599692775540289960061302947374802036899785088768320302769096370605712197832842796671256716791219233092729975406067712 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 5, 0⟩,
  ⟨(15984571207165622465057834828833206642778416509444559683459190761675688396081397409839538975596356848702958309283218075691253760 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 5, 1⟩,
  ⟨(50977438415938656995168600535077610125189370666427756383215103304594012697330645921694519248315291778865996575095913741025280 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 5, 2⟩,
  ⟨(-36537870091479602789014191595316389365297651734465334957896395380313415397470263774495836864161346049369043405062799129816596480 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 5, 3⟩,
  ⟨(1733404573728313900504108182785431577122214545827333005396469079256433796514943400101471603716385358148938657192640956646555648 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 6, 0⟩,
  ⟨(1551956648586948875947283678603777910847702468231340828179856683936145397603301646248280972825734803074382380415825090950725632 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 6, 1⟩,
  ⟨(-282796281207466636585344861329068743013992092897866149735251135167306489351150503187726195637750556032019622940723982173732864 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 6, 2⟩,
  ⟨(2162381661933415848174386508218143600646047749979920121799002064449445078781895956121324760058745665323683024768037177157222400 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 7, 0⟩,
  ⟨(-25482453038287239266837195764828870606964150578307119264645349565294263674931275251469755101677643600482690452915602574595325952 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 7, 1⟩,
  ⟨(-3277895305088227359484382967951990660535189648571297570951868406978136423245595242641488038128457817709148029923561411021111296 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 0, 8, 0⟩,
  ⟨(152837635629834618503235554449401231534875097216348492869458646161498817166066838198533797508239428231132504579250761298618455369 / 780334430243349964757304533359389307920026530166931085986094625302314572400689429479379696818442653917031563587209945164380708601856 : ℚ), 1, 0, 0⟩,
  ⟨(66594768358787049268209611905838702305407405418959426315747966446181876267671039931207764695350521863845878614738912445202432 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 0, 1⟩,
  ⟨(126041649395700461303935466158084929963678321260748598172150718776670400514917888356368292755541841653752408643800815158427648 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 0, 2⟩,
  ⟨(-363529522571968366507327201913712166907114628449821044919472642853380276547757297202367422437128262376397490973474452924268544 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 0, 3⟩,
  ⟨(-696729123508226902343846670911104288401529966748256870403781056549240751412256881677220390977752489529615322652110067651837952 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 0, 4⟩,
  ⟨(-1007127004717689554073932609340476795179807099296708906849892283394443932932682882463097659618667701355750920015899169745010688 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 0, 5⟩,
  ⟨(810163490512443784496637800513384347936232485846059749406289908548727876478298757662778006397526011365785057805981202071420928 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 0, 6⟩,
  ⟨(3026373603540947120913746755856761291377792605736311900889822949160284709404750569654932413615679591172692329055837420599115776 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 0, 7⟩,
  ⟨(11553573039210123142402122478282656457199864004205518851194323165425437020879025207880307215298458018112858429534295422398365696 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 1, 0⟩,
  ⟨(143734475673911779295178496727435746985503059568964375872550286432881189888715286412364895309280319480253707207945826930262016 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 1, 1⟩,
  ⟨(13809816762994324918151891871081197904906481428137600830237721533592706292218432865781590430398732164668475318213125357910884352 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 1, 2⟩,
  ⟨(-524784295350366621414874052870001490898385555267790217512869210110378862454812164407925713155074390402171635371584830805377024 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 1, 3⟩,
  ⟨(-23341249833565552205968102148898710474750432465670713917288161874029134637897225469542038337085974380949585485474917049998245888 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 1, 4⟩,
  ⟨(1121754249919859021482517993368124986816121459166564914700866592111100804293229637448093356567789721443572520943272512809074688 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 1, 5⟩,
  ⟨(28036345261819203800303891557020602446767073616132631096566441371292686496380960266856595818692728436100541964915284031519588352 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 1, 6⟩,
  ⟨(-385371757546247081431192790767393473147717690921611271386124651814055974848130790425378433078908226119182630118149139243991040 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 2, 0⟩,
  ⟨(-2307931356221712143633039546690544246839169699198548710844400637957352506726180192529001646129816525192612759086726848545030144 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 2, 1⟩,
  ⟨(3482556839867776445098819662611203370680352047020739110005460707239696330612666490922242540265142364339578613769708441920602112 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 2, 2⟩,
  ⟨(8909736446499803977087677089036753278067868752169926062766441646794467476086088454863231751884521455350482709681766536583315456 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 2, 3⟩,
  ⟨(-4288357324028917286973789064142020902110069456499033105506745656041068944192394582976275133995681630009361764462074991382364160 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 2, 4⟩,
  ⟨(-3414572321348642982362197497753034501675767451057027132482199142744869218179278829676727783754417736541105442792212327791853568 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 2, 5⟩,
  ⟨(10274717608225871028902966237270498360123095847055019936245240224589112437779002787787773005945627393808408444606478612929970176 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 3, 0⟩,
  ⟨(-296638333992023191262144956961310349836655197288100415991804836038693960643135111695302598225876873522177255664449457622089728 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 3, 1⟩,
  ⟨(-55473968796502905339850450773584617112426094240069105339992427996104644405414896098243328934728825578483370783925043272024588288 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 3, 2⟩,
  ⟨(2043548064999847424549771783891050734055635932229745547581892244900541822784511188878638947073418185542602137587202881606385664 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 3, 3⟩,
  ⟨(136107700191554098926902297415080894637557188237112232874190983641836393889660687869436408974204782298573899481939206572360073216 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 3, 4⟩,
  ⟨(4112531307277466416856014915771895898310780797004578538994048022679174950550755108162398026332055190679446727792379202849734656 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 4, 0⟩,
  ⟨(13070940682345038203754910788260970282295915061332985117814883658822572323059964256682248732873162882608574044203339462247186432 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 4, 1⟩,
  ⟨(-18541350324831099124580237103693666834435454974195741833734140946885495952214024747319463096036614725016597725289878209857323008 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 4, 2⟩,
  ⟨(-25768456288053686229760591621673787598202193466310741378133763558158250545533668076205643839089227151241313363301642847303761920 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 4, 3⟩,
  ⟨(-10043549120470268120473642100190202767362754646617948400767442433797748211616965914749476777049635242559914430698192956146319360 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 5, 0⟩,
  ⟨(-11795979493215593900149733216880615369417710898196226584616555978806325598368441799160583018356714518691825666290719045848137728 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 5, 1⟩,
  ⟨(136511318981086779417448230840475372209291368759777275261810249041149886698514091242796603094221618235309029278850494514367299584 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 5, 2⟩,
  ⟨(-19259054529671996788912165233765768638565053166943665680667336483713072874405608532312964923026454201766224645014069613034471424 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 6, 0⟩,
  ⟨(39114626085723755806581018604877003282986720684750071717089833806251948173559840787706047957049650583726595343158597727018811392 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 1, 7, 0⟩,
  ⟨(148773500872312773618774281012420630936175763259960163149320067270938648207123742492083321694076454051331200610389709176176640 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 0, 0⟩,
  ⟨(-5340671933467372413688248442036659086489528927555050166119453097579897445258694871276290394888680506686234988911611784258912256 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 0, 1⟩,
  ⟨(-3539543556339199683229011838360438947674103830774394356447601000630812288455091715784349983575467316269918930014973373892788224 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 0, 2⟩,
  ⟨(-5459481725972976551438584562162589466657194145045420259399585236225605442412739832998807987500047321198296758609544377620496384 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 0, 3⟩,
  ⟨(21946565019261258969719952389531906064797277303105322671660161949730652830895233008612582576880111690134057582099171574586277888 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 0, 4⟩,
  ⟨(-6931913334387851460588368358857361663098622705624633989162411317447420249732670446595008534932114528383857327070722666841243648 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 0, 5⟩,
  ⟨(-25840493140916541462277090207486535978498950105000981555478229428672056307240498929381729079409847836380389062716003886768848896 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 0, 6⟩,
  ⟨(-385371757546247081431192790767393473147717690921611271386124651814055974848130790425378433078908226119182630118149139243991040 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 1, 0⟩,
  ⟨(-2307931356221712143633039546690544246839169699198548710844400637957352506726180192529001646129816525192612759086726848545030144 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 1, 1⟩,
  ⟨(3482556839867776445098819662611203370680352047020739110005460707239696330612666490922242540265142364339578613769708441920602112 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 1, 2⟩,
  ⟨(8909736446499803977087677089036753278067868752169926062766441646794467476086088454863231751884521455350482709681766536583315456 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 1, 3⟩,
  ⟨(-4288357324028917286973789064142020902110069456499033105506745656041068944192394582976275133995681630009361764462074991382364160 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 1, 4⟩,
  ⟨(-3414572321348642982362197497753034501675767451057027132482199142744869218179278829676727783754417736541105442792212327791853568 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 1, 5⟩,
  ⟨(-4731540638690611953691612288045780212292174028058565306194487298888366260537014973174049953413571028568602838860826375993950208 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 2, 0⟩,
  ⟨(-12053420008318112389997807112954331916112252353645249940538059795195406398794381258563752154022432577375900863041712818149654528 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 2, 1⟩,
  ⟨(43611349505325280138820933236712938550811034501969839103502302743741537404886646734350961617888101125666028242004596414004330496 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 2, 2⟩,
  ⟨(-4837226844589403131998978062314179601788235985923372563210011659663518239216394686966564256836478324742303912094552396773982208 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 2, 3⟩,
  ⟨(-113067017486342229702524314719562050040922966738055979514468554251872948049181162420610548378539825960009102462074235289774063616 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 2, 4⟩,
  ⟨(4366410926930563042877298630182042769313178303477682503541555806272153803032337504312467138773018058938295997485897323477204992 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 3, 0⟩,
  ⟨(24537302284239491316084353844281428773140097202128364722593052330865421133241211248089585357313913464839103956724008439271915520 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 3, 1⟩,
  ⟨(-2749450379101017864628510335330331325760679926527496546820988242790621631365430662074827093460252258384701438816637087364677632 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 3, 2⟩,
  ⟨(-78486871976483697330950739370089648201125092692900235664357303874870227714336752155932654365230927082412470537270729329204002816 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 3, 3⟩,
  ⟨(17976739436397235101931312635338643113221228969776825055938551883655055000405176893698178642864096814666538321813891830278782976 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 4, 0⟩,
  ⟨(-10122282024134363427275790563197088703130543782857401275433692175799830837232939788793555937101468004886565319426215581772152832 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 4, 1⟩,
  ⟨(-79725331983049346944819967432970146734064207297990335240106496594689693931419261431948074229942419614928842138438581284333682688 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 4, 2⟩,
  ⟨(-15898425670054013836782251056826432517424597834941364624132824506121299489410984934090227102486529924904461201957765610305748992 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 5, 0⟩,
  ⟨(-59370182998209269279386384036704594813760314958270083519144623079588210988334437750160402369798909989173963367261367362517991424 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 5, 1⟩,
  ⟨(-6532025043033499858802984240929626323105734571038494579455729420683838196136023999773760429061477321185747441206360055415308288 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 2, 6, 0⟩,
  ⟨(-11200166723203318695954693812288376631588021273747966239749923709367293022734504617454680264209249195730713028498346758635520 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 0, 0⟩,
  ⟨(-2225557698843021010602335554731633648683024467665990629668544058204747772238332225286621517775694852559198765885907736123670528 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 0, 1⟩,
  ⟨(-434578623913183055983898816030888845145754297407163420025037768479225532677587326176018727833858581881418767875295445140897792 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 0, 2⟩,
  ⟨(12940182328212012560184145548139345700657991585905403106390306629085970322817584621132020546000615151177018806916476324030709760 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 0, 3⟩,
  ⟨(-9014496150398098782707318438491305597559701351354394649852195395370582819270783437171610792910450691057640052370765997615874048 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 0, 4⟩,
  ⟨(4241752075507054690047206498544350431886985970334647103061939015644664884838487483257817403081221519255804975816244538726416384 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 0, 5⟩,
  ⟨(10274717608225871028902966237270498360123095847055019936245240224589112437779002787787773005945627393808408444606478612929970176 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 1, 0⟩,
  ⟨(-296638333992023191262144956961310349836655197288100415991804836038693960643135111695302598225876873522177255664449457622089728 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 1, 1⟩,
  ⟨(-55473968796502905339850450773584617112426094240069105339992427996104644405414896098243328934728825578483370783925043272024588288 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 1, 2⟩,
  ⟨(2043548064999847424549771783891050734055635932229745547581892244900541822784511188878638947073418185542602137587202881606385664 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 1, 3⟩,
  ⟨(136107700191554098926902297415080894637557188237112232874190983641836393889660687869436408974204782298573899481939206572360073216 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 1, 4⟩,
  ⟨(4366410926930563042877298630182042769313178303477682503541555806272153803032337504312467138773018058938295997485897323477204992 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 2, 0⟩,
  ⟨(24537302284239491316084353844281428773140097202128364722593052330865421133241211248089585357313913464839103956724008439271915520 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 2, 1⟩,
  ⟨(-2749450379101017864628510335330331325760679926527496546820988242790621631365430662074827093460252258384701438816637087364677632 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 2, 2⟩,
  ⟨(-78486871976483697330950739370089648201125092692900235664357303874870227714336752155932654365230927082412470537270729329204002816 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 2, 3⟩,
  ⟨(-33531612906437329132691933701505422346299735275614297778649759667929688141041623192429295417734826943859800069282651968928481280 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 3, 0⟩,
  ⟨(8996215456418029304275976792095564523552894981566639393298654811842798852418231142719469139748275762287334715999806084651941888 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 3, 1⟩,
  ⟨(281362017999383428294138052136146201921473574077273157983679808838030201538956469071237429816230275710012212310392320494292434944 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 3, 2⟩,
  ⟨(-17952929757857220203838547067360846168154386629605235348496083497491561426462508069052914116759792692267291363717962674143756288 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 4, 0⟩,
  ⟨(-51944033563178693355508045595523131341726043715064721287853660069502261659952584619810000412413692826560770871510146105561055232 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 4, 1⟩,
  ⟨(82484510884908826236101684592938018995257369075649838291874143236923520032151572660572302782264464910463151942282253623657234432 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 3, 5, 0⟩,
  ⟨(-631648438158020995777059771445077894291528936970195301132257346735640712328467976871157078108898370516637075075846196191821824 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 0, 0⟩,
  ⟨(-8983888977110976378429285862601745217417561176049436625293027288252188491966094453572874706093449764360983761396835318061072384 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 0, 1⟩,
  ⟨(8107877102585665033919631276172302539315218772138037482805870355044200639478911433381925546084724239102890409295864430791229440 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 0, 2⟩,
  ⟨(-1495813386751478036711666188763955370521643045906851235393953928176995459736943207498377791979726088489035220262354705411211264 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 0, 3⟩,
  ⟨(-15597705875047338903077369051086196954290964745757601422505497347141719672227210738874096492999426942457451684122452055732256768 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 0, 4⟩,
  ⟨(4112531307277466416856014915771895898310780797004578538994048022679174950550755108162398026332055190679446727792379202849734656 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 1, 0⟩,
  ⟨(13070940682345038203754910788260970282295915061332985117814883658822572323059964256682248732873162882608574044203339462247186432 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 1, 1⟩,
  ⟨(-18541350324831099124580237103693666834435454974195741833734140946885495952214024747319463096036614725016597725289878209857323008 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 1, 2⟩,
  ⟨(-25768456288053686229760591621673787598202193466310741378133763558158250545533668076205643839089227151241313363301642847303761920 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 1, 3⟩,
  ⟨(17976739436397235101931312635338643113221228969776825055938551883655055000405176893698178642864096814666538321813891830278782976 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 2, 0⟩,
  ⟨(-10122282024134363427275790563197088703130543782857401275433692175799830837232939788793555937101468004886565319426215581772152832 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 2, 1⟩,
  ⟨(-79725331983049346944819967432970146734064207297990335240106496594689693931419261431948074229942419614928842138438581284333682688 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 2, 2⟩,
  ⟨(-17952929757857220203838547067360846168154386629605235348496083497491561426462508069052914116759792692267291363717962674143756288 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 3, 0⟩,
  ⟨(-51944033563178693355508045595523131341726043715064721287853660069502261659952584619810000412413692826560770871510146105561055232 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 3, 1⟩,
  ⟨(-18440646894401616810975730224823697394831341935691832061396612513638030002084326823737698642547231796376228808034377853699096576 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 4, 4, 0⟩,
  ⟨(-693921484599692775540289960061302947374802036899785088768320302769096370605712197832842796671256716791219233092729975406067712 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 0, 0⟩,
  ⟨(15984571207165622465057834828833206642778416509444559683459190761675688396081397409839538975596356848702958309283218075691253760 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 0, 1⟩,
  ⟨(50977438415938656995168600535077610125189370666427756383215103304594012697330645921694519248315291778865996575095913741025280 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 0, 2⟩,
  ⟨(-36537870091479602789014191595316389365297651734465334957896395380313415397470263774495836864161346049369043405062799129816596480 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 0, 3⟩,
  ⟨(-10043549120470268120473642100190202767362754646617948400767442433797748211616965914749476777049635242559914430698192956146319360 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 1, 0⟩,
  ⟨(-11795979493215593900149733216880615369417710898196226584616555978806325598368441799160583018356714518691825666290719045848137728 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 1, 1⟩,
  ⟨(136511318981086779417448230840475372209291368759777275261810249041149886698514091242796603094221618235309029278850494514367299584 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 1, 2⟩,
  ⟨(-15898425670054013836782251056826432517424597834941364624132824506121299489410984934090227102486529924904461201957765610305748992 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 2, 0⟩,
  ⟨(-59370182998209269279386384036704594813760314958270083519144623079588210988334437750160402369798909989173963367261367362517991424 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 2, 1⟩,
  ⟨(82484510884908826236101684592938018995257369075649838291874143236923520032151572660572302782264464910463151942282253623657234432 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 5, 3, 0⟩,
  ⟨(1733404573728313900504108182785431577122214545827333005396469079256433796514943400101471603716385358148938657192640956646555648 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 6, 0, 0⟩,
  ⟨(1551956648586948875947283678603777910847702468231340828179856683936145397603301646248280972825734803074382380415825090950725632 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 6, 0, 1⟩,
  ⟨(-282796281207466636585344861329068743013992092897866149735251135167306489351150503187726195637750556032019622940723982173732864 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 6, 0, 2⟩,
  ⟨(-19259054529671996788912165233765768638565053166943665680667336483713072874405608532312964923026454201766224645014069613034471424 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 6, 1, 0⟩,
  ⟨(-6532025043033499858802984240929626323105734571038494579455729420683838196136023999773760429061477321185747441206360055415308288 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 6, 2, 0⟩,
  ⟨(2162381661933415848174386508218143600646047749979920121799002064449445078781895956121324760058745665323683024768037177157222400 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 7, 0, 0⟩,
  ⟨(-25482453038287239266837195764828870606964150578307119264645349565294263674931275251469755101677643600482690452915602574595325952 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 7, 0, 1⟩,
  ⟨(39114626085723755806581018604877003282986720684750071717089833806251948173559840787706047957049650583726595343158597727018811392 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 7, 1, 0⟩,
  ⟨(-3277895305088227359484382967951990660535189648571297570951868406978136423245595242641488038128457817709148029923561411021111296 / 11906958469289397655598518880605915953369545443220994354035867695652993353282004233999323987097818815872674004931792376165477121 : ℚ), 8, 0, 0⟩]

def DGp : List UMono := [⟨(1 : ℚ), 0, 0, 0⟩, ⟨(-1 : ℚ), 2, 0, 0⟩, ⟨(-1 : ℚ), 0, 2, 0⟩, ⟨(-1 : ℚ), 0, 0, 2⟩, ⟨(2 : ℚ), 1, 1, 1⟩]
def NUp : List UMono := [⟨(-1 : ℚ), 0, 0, 1⟩, ⟨(1 : ℚ), 0, 0, 3⟩, ⟨(3 : ℚ), 1, 1, 0⟩, ⟨(-3 : ℚ), 1, 1, 2⟩, ⟨(-2 : ℚ), 1, 3, 0⟩, ⟨(-1 : ℚ), 2, 0, 1⟩, ⟨(1 : ℚ), 2, 0, 3⟩, ⟨(6 : ℚ), 2, 2, 1⟩, ⟨(-3 : ℚ), 3, 1, 0⟩, ⟨(-3 : ℚ), 3, 1, 2⟩, ⟨(2 : ℚ), 4, 0, 1⟩]
def NVp : List UMono := [⟨(-1 : ℚ), 0, 0, 1⟩, ⟨(1 : ℚ), 0, 0, 3⟩, ⟨(3 : ℚ), 1, 1, 0⟩, ⟨(-3 : ℚ), 1, 1, 2⟩, ⟨(-2 : ℚ), 3, 1, 0⟩, ⟨(-1 : ℚ), 0, 2, 1⟩, ⟨(1 : ℚ), 0, 2, 3⟩, ⟨(6 : ℚ), 2, 2, 1⟩, ⟨(-3 : ℚ), 1, 3, 0⟩, ⟨(-3 : ℚ), 1, 3, 2⟩, ⟨(2 : ℚ), 0, 4, 1⟩]

def Q2uu : List UMono := nz (udu (nz (udu P7)))
def Q2vv : List UMono := nz (udv (nz (udv P7)))
def Q2tt : List UMono := nz (udt (nz (udt P7)))
def Q3uuu : List UMono := nz (udu Q2uu)
def Q3uuv : List UMono := nz (udv Q2uu)
def Q3uut : List UMono := nz (udt Q2uu)
def Q3vvu : List UMono := nz (udu Q2vv)
def Q3vvv : List UMono := nz (udv Q2vv)
def Q3vvt : List UMono := nz (udt Q2vv)
def Q3ttu : List UMono := nz (udu Q2tt)
def Q3ttv : List UMono := nz (udv Q2tt)
def Q3ttt : List UMono := nz (udt Q2tt)

def Z7 : List ZU := [
  ⟨28969461156122419333, 28969461156122419334, 0, 0, 0⟩,
  ⟨-18480377064847724580, -18480377064847724579, 0, 0, 1⟩,
  ⟨294489317939540252, 294489317939540253, 0, 0, 2⟩,
  ⟨-2907260925736881392, -2907260925736881391, 0, 0, 3⟩,
  ⟨-2561175725892963374, -2561175725892963373, 0, 0, 4⟩,
  ⟨-799858087107449456, -799858087107449455, 0, 0, 5⟩,
  ⟨5497779518900278094, 5497779518900278095, 0, 0, 6⟩,
  ⟨-1802285261788040462, -1802285261788040461, 0, 0, 7⟩,
  ⟨-3798810469198172014, -3798810469198172013, 0, 0, 8⟩,
  ⟨3613010832310968, 3613010832310969, 0, 1, 0⟩,
  ⟨103171322192058434, 103171322192058435, 0, 1, 1⟩,
  ⟨195268846786317301, 195268846786317302, 0, 1, 2⟩,
  ⟨-563194713697790165, -563194713697790164, 0, 1, 3⟩,
  ⟨-1079401079898388173, -1079401079898388172, 0, 1, 4⟩,
  ⟨-1560282095017471875, -1560282095017471874, 0, 1, 5⟩,
  ⟨1255138212322846128, 1255138212322846129, 0, 1, 6⟩,
  ⟨4688581007478873238, 4688581007478873239, 0, 1, 7⟩,
  ⟨230485955134530869, 230485955134530870, 0, 2, 0⟩,
  ⟨-8273986055499839054, -8273986055499839053, 0, 2, 1⟩,
  ⟨-5483604758506697352, -5483604758506697351, 0, 2, 2⟩,
  ⟨-8458051015619936930, -8458051015619936929, 0, 2, 3⟩,
  ⟨34000510646905768790, 34000510646905768791, 0, 2, 4⟩,
  ⟨-10739201917130615337, -10739201917130615336, 0, 2, 5⟩,
  ⟨-40033142379590593592, -40033142379590593591, 0, 2, 6⟩,
  ⟨-17351753569871983, -17351753569871982, 0, 3, 0⟩,
  ⟨-3447924455075492344, -3447924455075492343, 0, 3, 1⟩,
  ⟨-673266869613074798, -673266869613074797, 0, 3, 2⟩,
  ⟨20047456476087950967, 20047456476087950968, 0, 3, 3⟩,
  ⟨-13965623871849928497, -13965623871849928496, 0, 3, 4⟩,
  ⟨6571494740896217401, 6571494740896217402, 0, 3, 5⟩,
  ⟨-978575436650090711, -978575436650090710, 0, 4, 0⟩,
  ⟨-13918205994824199545, -13918205994824199544, 0, 4, 1⟩,
  ⟨12561052789278217773, 12561052789278217774, 0, 4, 2⟩,
  ⟨-2317374902969655948, -2317374902969655947, 0, 4, 3⟩,
  ⟨-24164599982111601026, -24164599982111601025, 0, 4, 4⟩,
  ⟨-1075051371571891493, -1075051371571891492, 0, 5, 0⟩,
  ⟨24763947480549841777, 24763947480549841778, 0, 5, 1⟩,
  ⟨78976319806398956, 78976319806398957, 0, 5, 2⟩,
  ⟨-56605953595485678943, -56605953595485678942, 0, 5, 3⟩,
  ⟨2685460827820633251, 2685460827820633252, 0, 6, 0⟩,
  ⟨2404354326406244379, 2404354326406244380, 0, 6, 1⟩,
  ⟨-438119494402021188, -438119494402021187, 0, 6, 2⟩,
  ⟨3350049570614568793, 3350049570614568794, 0, 7, 0⟩,
  ⟨-39478452098410700963, -39478452098410700962, 0, 7, 1⟩,
  ⟨-5078248651772213337, -5078248651772213336, 0, 8, 0⟩,
  ⟨3613010832310968, 3613010832310969, 1, 0, 0⟩,
  ⟨103171322192058434, 103171322192058435, 1, 0, 1⟩,
  ⟨195268846786317301, 195268846786317302, 1, 0, 2⟩,
  ⟨-563194713697790165, -563194713697790164, 1, 0, 3⟩,
  ⟨-1079401079898388173, -1079401079898388172, 1, 0, 4⟩,
  ⟨-1560282095017471875, -1560282095017471874, 1, 0, 5⟩,
  ⟨1255138212322846128, 1255138212322846129, 1, 0, 6⟩,
  ⟨4688581007478873238, 4688581007478873239, 1, 0, 7⟩,
  ⟨17899265000454734245, 17899265000454734246, 1, 1, 0⟩,
  ⟨222679292462814666, 222679292462814667, 1, 1, 1⟩,
  ⟨21394729492743710867, 21394729492743710868, 1, 1, 2⟩,
  ⟨-813017162627925953, -813017162627925952, 1, 1, 3⟩,
  ⟨-36161213054604334312, -36161213054604334311, 1, 1, 4⟩,
  ⟨1737867282836218310, 1737867282836218311, 1, 1, 5⟩,
  ⟨43435045745801052611, 43435045745801052612, 1, 1, 6⟩,
  ⟨-597033591998034491, -597033591998034490, 1, 2, 0⟩,
  ⟨-3575541073542696623, -3575541073542696622, 1, 2, 1⟩,
  ⟨5395318620861998785, 5395318620861998786, 1, 2, 2⟩,
  ⟨13803325880130741250, 13803325880130741251, 1, 2, 3⟩,
  ⟨-6643697486390948026, -6643697486390948025, 1, 2, 4⟩,
  ⟨-5289994241228745037, -5289994241228745036, 1, 2, 5⟩,
  ⟨15918010181813554295, 15918010181813554296, 1, 3, 0⟩,
  ⟨-459564165249750453, -459564165249750452, 1, 3, 1⟩,
  ⟨-85942527454125698140, -85942527454125698139, 1, 3, 2⟩,
  ⟨3165947731707028196, 3165947731707028197, 1, 3, 3⟩,
  ⟨210863581860181555943, 210863581860181555944, 1, 3, 4⟩,
  ⟨6371300673982535509, 6371300673982535510, 1, 4, 0⟩,
  ⟨20250032633585488349, 20250032633585488350, 1, 4, 1⟩,
  ⟨-28725013621682919132, -28725013621682919131, 1, 4, 2⟩,
  ⟨-39921539958866280220, -39921539958866280219, 1, 4, 3⟩,
  ⟨-15559874563676258567, -15559874563676258566, 1, 5, 0⟩,
  ⟨-18274810932725146248, -18274810932725146247, 1, 5, 1⟩,
  ⟨211488884495867505233, 211488884495867505234, 1, 5, 2⟩,
  ⟨-29836910150210524835, -29836910150210524834, 1, 6, 0⟩,
  ⟨60597968725866462783, 60597968725866462784, 1, 7, 0⟩,
  ⟨230485955134530869, 230485955134530870, 2, 0, 0⟩,
  ⟨-8273986055499839054, -8273986055499839053, 2, 0, 1⟩,
  ⟨-5483604758506697352, -5483604758506697351, 2, 0, 2⟩,
  ⟨-8458051015619936930, -8458051015619936929, 2, 0, 3⟩,
  ⟨34000510646905768790, 34000510646905768791, 2, 0, 4⟩,
  ⟨-10739201917130615337, -10739201917130615336, 2, 0, 5⟩,
  ⟨-40033142379590593592, -40033142379590593591, 2, 0, 6⟩,
  ⟨-597033591998034491, -597033591998034490, 2, 1, 0⟩,
  ⟨-3575541073542696623, -3575541073542696622, 2, 1, 1⟩,
  ⟨5395318620861998785, 5395318620861998786, 2, 1, 2⟩,
  ⟨13803325880130741250, 13803325880130741251, 2, 1, 3⟩,
  ⟨-6643697486390948026, -6643697486390948025, 2, 1, 4⟩,
  ⟨-5289994241228745037, -5289994241228745036, 2, 1, 5⟩,
  ⟨-7330295092688844973, -7330295092688844972, 2, 2, 0⟩,
  ⟨-18673648243575658688, -18673648243575658687, 2, 2, 1⟩,
  ⟨67564475437516712149, 67564475437516712150, 2, 2, 2⟩,
  ⟨-7494028458969135941, -7494028458969135940, 2, 2, 3⟩,
  ⟨-175168019618755970566, -175168019618755970565, 2, 2, 4⟩,
  ⟨6764621300853831698, 6764621300853831699, 2, 3, 0⟩,
  ⟨38014186130240836392, 38014186130240836393, 2, 3, 1⟩,
  ⟨-4259560291358523136, -4259560291358523135, 2, 3, 2⟩,
  ⟨-121595052525836739176, -121595052525836739175, 2, 3, 3⟩,
  ⟨27850295482115002864, 27850295482115002865, 2, 4, 0⟩,
  ⟨-15681850778493632640, -15681850778493632639, 2, 4, 1⟩,
  ⟨-123513725110910818353, -123513725110910818352, 2, 4, 2⟩,
  ⟨-24630487312675003308, -24630487312675003307, 2, 5, 0⟩,
  ⟨-91978700874953895549, -91978700874953895548, 2, 5, 1⟩,
  ⟨-10119678720865787971, -10119678720865787970, 2, 6, 0⟩,
  ⟨-17351753569871983, -17351753569871982, 3, 0, 0⟩,
  ⟨-3447924455075492344, -3447924455075492343, 3, 0, 1⟩,
  ⟨-673266869613074798, -673266869613074797, 3, 0, 2⟩,
  ⟨20047456476087950967, 20047456476087950968, 3, 0, 3⟩,
  ⟨-13965623871849928497, -13965623871849928496, 3, 0, 4⟩,
  ⟨6571494740896217401, 6571494740896217402, 3, 0, 5⟩,
  ⟨15918010181813554295, 15918010181813554296, 3, 1, 0⟩,
  ⟨-459564165249750453, -459564165249750452, 3, 1, 1⟩,
  ⟨-85942527454125698140, -85942527454125698139, 3, 1, 2⟩,
  ⟨3165947731707028196, 3165947731707028197, 3, 1, 3⟩,
  ⟨210863581860181555943, 210863581860181555944, 3, 1, 4⟩,
  ⟨6764621300853831698, 6764621300853831699, 3, 2, 0⟩,
  ⟨38014186130240836392, 38014186130240836393, 3, 2, 1⟩,
  ⟨-4259560291358523136, -4259560291358523135, 3, 2, 2⟩,
  ⟨-121595052525836739176, -121595052525836739175, 3, 2, 3⟩,
  ⟨-51948537761269294792, -51948537761269294791, 3, 3, 0⟩,
  ⟨13937302677633126157, 13937302677633126158, 3, 3, 1⟩,
  ⟨435897475537834492516, 435897475537834492517, 3, 3, 2⟩,
  ⟨-27813408560266928153, -27813408560266928152, 3, 4, 0⟩,
  ⟨-80473808300208296813, -80473808300208296812, 3, 4, 1⟩,
  ⟨127788357225187298376, 127788357225187298377, 3, 5, 0⟩,
  ⟨-978575436650090711, -978575436650090710, 4, 0, 0⟩,
  ⟨-13918205994824199545, -13918205994824199544, 4, 0, 1⟩,
  ⟨12561052789278217773, 12561052789278217774, 4, 0, 2⟩,
  ⟨-2317374902969655948, -2317374902969655947, 4, 0, 3⟩,
  ⟨-24164599982111601026, -24164599982111601025, 4, 0, 4⟩,
  ⟨6371300673982535509, 6371300673982535510, 4, 1, 0⟩,
  ⟨20250032633585488349, 20250032633585488350, 4, 1, 1⟩,
  ⟨-28725013621682919132, -28725013621682919131, 4, 1, 2⟩,
  ⟨-39921539958866280220, -39921539958866280219, 4, 1, 3⟩,
  ⟨27850295482115002864, 27850295482115002865, 4, 2, 0⟩,
  ⟨-15681850778493632640, -15681850778493632639, 4, 2, 1⟩,
  ⟨-123513725110910818353, -123513725110910818352, 4, 2, 2⟩,
  ⟨-27813408560266928153, -27813408560266928152, 4, 3, 0⟩,
  ⟨-80473808300208296813, -80473808300208296812, 4, 3, 1⟩,
  ⟨-28568999773707505912, -28568999773707505911, 4, 4, 0⟩,
  ⟨-1075051371571891493, -1075051371571891492, 5, 0, 0⟩,
  ⟨24763947480549841777, 24763947480549841778, 5, 0, 1⟩,
  ⟨78976319806398956, 78976319806398957, 5, 0, 2⟩,
  ⟨-56605953595485678943, -56605953595485678942, 5, 0, 3⟩,
  ⟨-15559874563676258567, -15559874563676258566, 5, 1, 0⟩,
  ⟨-18274810932725146248, -18274810932725146247, 5, 1, 1⟩,
  ⟨211488884495867505233, 211488884495867505234, 5, 1, 2⟩,
  ⟨-24630487312675003308, -24630487312675003307, 5, 2, 0⟩,
  ⟨-91978700874953895549, -91978700874953895548, 5, 2, 1⟩,
  ⟨127788357225187298376, 127788357225187298377, 5, 3, 0⟩,
  ⟨2685460827820633251, 2685460827820633252, 6, 0, 0⟩,
  ⟨2404354326406244379, 2404354326406244380, 6, 0, 1⟩,
  ⟨-438119494402021188, -438119494402021187, 6, 0, 2⟩,
  ⟨-29836910150210524835, -29836910150210524834, 6, 1, 0⟩,
  ⟨-10119678720865787971, -10119678720865787970, 6, 2, 0⟩,
  ⟨3350049570614568793, 3350049570614568794, 7, 0, 0⟩,
  ⟨-39478452098410700963, -39478452098410700962, 7, 0, 1⟩,
  ⟨60597968725866462783, 60597968725866462784, 7, 1, 0⟩,
  ⟨-5078248651772213337, -5078248651772213336, 8, 0, 0⟩]
def Z2uu : List ZU := [
  ⟨460971910269061738, 460971910269061739, 0, 0, 0⟩,
  ⟨-16547972110999678107, -16547972110999678106, 0, 0, 1⟩,
  ⟨-10967209517013394704, -10967209517013394703, 0, 0, 2⟩,
  ⟨-16916102031239873859, -16916102031239873858, 0, 0, 3⟩,
  ⟨68001021293811537580, 68001021293811537581, 0, 0, 4⟩,
  ⟨-21478403834261230674, -21478403834261230673, 0, 0, 5⟩,
  ⟨-80066284759181187184, -80066284759181187183, 0, 0, 6⟩,
  ⟨-1194067183996068981, -1194067183996068980, 0, 1, 0⟩,
  ⟨-7151082147085393245, -7151082147085393244, 0, 1, 1⟩,
  ⟨10790637241723997570, 10790637241723997571, 0, 1, 2⟩,
  ⟨27606651760261482500, 27606651760261482501, 0, 1, 3⟩,
  ⟨-13287394972781896051, -13287394972781896050, 0, 1, 4⟩,
  ⟨-10579988482457490073, -10579988482457490072, 0, 1, 5⟩,
  ⟨-14660590185377689946, -14660590185377689945, 0, 2, 0⟩,
  ⟨-37347296487151317375, -37347296487151317374, 0, 2, 1⟩,
  ⟨135128950875033424299, 135128950875033424300, 0, 2, 2⟩,
  ⟨-14988056917938271882, -14988056917938271881, 0, 2, 3⟩,
  ⟨-350336039237511941132, -350336039237511941131, 0, 2, 4⟩,
  ⟨13529242601707663397, 13529242601707663398, 0, 3, 0⟩,
  ⟨76028372260481672784, 76028372260481672785, 0, 3, 1⟩,
  ⟨-8519120582717046271, -8519120582717046270, 0, 3, 2⟩,
  ⟨-243190105051673478351, -243190105051673478350, 0, 3, 3⟩,
  ⟨55700590964230005728, 55700590964230005729, 0, 4, 0⟩,
  ⟨-31363701556987265280, -31363701556987265279, 0, 4, 1⟩,
  ⟨-247027450221821636705, -247027450221821636704, 0, 4, 2⟩,
  ⟨-49260974625350006615, -49260974625350006614, 0, 5, 0⟩,
  ⟨-183957401749907791097, -183957401749907791096, 0, 5, 1⟩,
  ⟨-20239357441731575942, -20239357441731575941, 0, 6, 0⟩,
  ⟨-104110521419231898, -104110521419231897, 1, 0, 0⟩,
  ⟨-20687546730452954061, -20687546730452954060, 1, 0, 1⟩,
  ⟨-4039601217678448787, -4039601217678448786, 1, 0, 2⟩,
  ⟨120284738856527705804, 120284738856527705805, 1, 0, 3⟩,
  ⟨-83793743231099570982, -83793743231099570981, 1, 0, 4⟩,
  ⟨39428968445377304410, 39428968445377304411, 1, 0, 5⟩,
  ⟨95508061090881325775, 95508061090881325776, 1, 1, 0⟩,
  ⟨-2757384991498502715, -2757384991498502714, 1, 1, 1⟩,
  ⟨-515655164724754188836, -515655164724754188835, 1, 1, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 1, 1, 3⟩,
  ⟨1265181491161089335660, 1265181491161089335661, 1, 1, 4⟩,
  ⟨40587727805122990193, 40587727805122990194, 1, 2, 0⟩,
  ⟨228085116781445018353, 228085116781445018354, 1, 2, 1⟩,
  ⟨-25557361748151138812, -25557361748151138811, 1, 2, 2⟩,
  ⟨-729570315155020435052, -729570315155020435051, 1, 2, 3⟩,
  ⟨-311691226567615768751, -311691226567615768750, 1, 3, 0⟩,
  ⟨83623816065798756943, 83623816065798756944, 1, 3, 1⟩,
  ⟨2615384853227006955099, 2615384853227006955100, 1, 3, 2⟩,
  ⟨-166880451361601568915, -166880451361601568914, 1, 4, 0⟩,
  ⟨-482842849801249780874, -482842849801249780873, 1, 4, 1⟩,
  ⟨766730143351123790259, 766730143351123790260, 1, 5, 0⟩,
  ⟨-11742905239801088526, -11742905239801088525, 2, 0, 0⟩,
  ⟨-167018471937890394531, -167018471937890394530, 2, 0, 1⟩,
  ⟨150732633471338613277, 150732633471338613278, 2, 0, 2⟩,
  ⟨-27808498835635871376, -27808498835635871375, 2, 0, 3⟩,
  ⟨-289975199785339212304, -289975199785339212303, 2, 0, 4⟩,
  ⟨76455608087790426119, 76455608087790426120, 2, 1, 0⟩,
  ⟨243000391603025860195, 243000391603025860196, 2, 1, 1⟩,
  ⟨-344700163460195029582, -344700163460195029581, 2, 1, 2⟩,
  ⟨-479058479506395362630, -479058479506395362629, 2, 1, 3⟩,
  ⟨334203545785380034371, 334203545785380034372, 2, 2, 0⟩,
  ⟨-188182209341923591680, -188182209341923591679, 2, 2, 1⟩,
  ⟨-1482164701330929820229, -1482164701330929820228, 2, 2, 2⟩,
  ⟨-333760902723203137830, -333760902723203137829, 2, 3, 0⟩,
  ⟨-965685699602499561748, -965685699602499561747, 2, 3, 1⟩,
  ⟨-342827997284490070933, -342827997284490070932, 2, 4, 0⟩,
  ⟨-21501027431437829851, -21501027431437829850, 3, 0, 0⟩,
  ⟨495278949610996835540, 495278949610996835541, 3, 0, 1⟩,
  ⟨1579526396127979123, 1579526396127979124, 3, 0, 2⟩,
  ⟨-1132119071909713578852, -1132119071909713578851, 3, 0, 3⟩,
  ⟨-311197491273525171331, -311197491273525171330, 3, 1, 0⟩,
  ⟨-365496218654502924949, -365496218654502924948, 3, 1, 1⟩,
  ⟨4229777689917350104674, 4229777689917350104675, 3, 1, 2⟩,
  ⟨-492609746253500066147, -492609746253500066146, 3, 2, 0⟩,
  ⟨-1839574017499077910967, -1839574017499077910966, 3, 2, 1⟩,
  ⟨2555767144503745967530, 2555767144503745967531, 3, 3, 0⟩,
  ⟨80563824834618997540, 80563824834618997541, 4, 0, 0⟩,
  ⟨72130629792187331375, 72130629792187331376, 4, 0, 1⟩,
  ⟨-13143584832060635616, -13143584832060635615, 4, 0, 2⟩,
  ⟨-895107304506315745049, -895107304506315745048, 4, 1, 0⟩,
  ⟨-303590361625973639118, -303590361625973639117, 4, 2, 0⟩,
  ⟨140702081965811889320, 140702081965811889321, 5, 0, 0⟩,
  ⟨-1658094988133249440427, -1658094988133249440426, 5, 0, 1⟩,
  ⟨2545114686486391436915, 2545114686486391436916, 5, 1, 0⟩,
  ⟨-284381924499243946826, -284381924499243946825, 6, 0, 0⟩]
def Z2vv : List ZU := [
  ⟨460971910269061738, 460971910269061739, 0, 0, 0⟩,
  ⟨-16547972110999678107, -16547972110999678106, 0, 0, 1⟩,
  ⟨-10967209517013394704, -10967209517013394703, 0, 0, 2⟩,
  ⟨-16916102031239873859, -16916102031239873858, 0, 0, 3⟩,
  ⟨68001021293811537580, 68001021293811537581, 0, 0, 4⟩,
  ⟨-21478403834261230674, -21478403834261230673, 0, 0, 5⟩,
  ⟨-80066284759181187184, -80066284759181187183, 0, 0, 6⟩,
  ⟨-104110521419231898, -104110521419231897, 0, 1, 0⟩,
  ⟨-20687546730452954061, -20687546730452954060, 0, 1, 1⟩,
  ⟨-4039601217678448787, -4039601217678448786, 0, 1, 2⟩,
  ⟨120284738856527705804, 120284738856527705805, 0, 1, 3⟩,
  ⟨-83793743231099570982, -83793743231099570981, 0, 1, 4⟩,
  ⟨39428968445377304410, 39428968445377304411, 0, 1, 5⟩,
  ⟨-11742905239801088526, -11742905239801088525, 0, 2, 0⟩,
  ⟨-167018471937890394531, -167018471937890394530, 0, 2, 1⟩,
  ⟨150732633471338613277, 150732633471338613278, 0, 2, 2⟩,
  ⟨-27808498835635871376, -27808498835635871375, 0, 2, 3⟩,
  ⟨-289975199785339212304, -289975199785339212303, 0, 2, 4⟩,
  ⟨-21501027431437829851, -21501027431437829850, 0, 3, 0⟩,
  ⟨495278949610996835540, 495278949610996835541, 0, 3, 1⟩,
  ⟨1579526396127979123, 1579526396127979124, 0, 3, 2⟩,
  ⟨-1132119071909713578852, -1132119071909713578851, 0, 3, 3⟩,
  ⟨80563824834618997540, 80563824834618997541, 0, 4, 0⟩,
  ⟨72130629792187331375, 72130629792187331376, 0, 4, 1⟩,
  ⟨-13143584832060635616, -13143584832060635615, 0, 4, 2⟩,
  ⟨140702081965811889320, 140702081965811889321, 0, 5, 0⟩,
  ⟨-1658094988133249440427, -1658094988133249440426, 0, 5, 1⟩,
  ⟨-284381924499243946826, -284381924499243946825, 0, 6, 0⟩,
  ⟨-1194067183996068981, -1194067183996068980, 1, 0, 0⟩,
  ⟨-7151082147085393245, -7151082147085393244, 1, 0, 1⟩,
  ⟨10790637241723997570, 10790637241723997571, 1, 0, 2⟩,
  ⟨27606651760261482500, 27606651760261482501, 1, 0, 3⟩,
  ⟨-13287394972781896051, -13287394972781896050, 1, 0, 4⟩,
  ⟨-10579988482457490073, -10579988482457490072, 1, 0, 5⟩,
  ⟨95508061090881325775, 95508061090881325776, 1, 1, 0⟩,
  ⟨-2757384991498502715, -2757384991498502714, 1, 1, 1⟩,
  ⟨-515655164724754188836, -515655164724754188835, 1, 1, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 1, 1, 3⟩,
  ⟨1265181491161089335660, 1265181491161089335661, 1, 1, 4⟩,
  ⟨76455608087790426119, 76455608087790426120, 1, 2, 0⟩,
  ⟨243000391603025860195, 243000391603025860196, 1, 2, 1⟩,
  ⟨-344700163460195029582, -344700163460195029581, 1, 2, 2⟩,
  ⟨-479058479506395362630, -479058479506395362629, 1, 2, 3⟩,
  ⟨-311197491273525171331, -311197491273525171330, 1, 3, 0⟩,
  ⟨-365496218654502924949, -365496218654502924948, 1, 3, 1⟩,
  ⟨4229777689917350104674, 4229777689917350104675, 1, 3, 2⟩,
  ⟨-895107304506315745049, -895107304506315745048, 1, 4, 0⟩,
  ⟨2545114686486391436915, 2545114686486391436916, 1, 5, 0⟩,
  ⟨-14660590185377689946, -14660590185377689945, 2, 0, 0⟩,
  ⟨-37347296487151317375, -37347296487151317374, 2, 0, 1⟩,
  ⟨135128950875033424299, 135128950875033424300, 2, 0, 2⟩,
  ⟨-14988056917938271882, -14988056917938271881, 2, 0, 3⟩,
  ⟨-350336039237511941132, -350336039237511941131, 2, 0, 4⟩,
  ⟨40587727805122990193, 40587727805122990194, 2, 1, 0⟩,
  ⟨228085116781445018353, 228085116781445018354, 2, 1, 1⟩,
  ⟨-25557361748151138812, -25557361748151138811, 2, 1, 2⟩,
  ⟨-729570315155020435052, -729570315155020435051, 2, 1, 3⟩,
  ⟨334203545785380034371, 334203545785380034372, 2, 2, 0⟩,
  ⟨-188182209341923591680, -188182209341923591679, 2, 2, 1⟩,
  ⟨-1482164701330929820229, -1482164701330929820228, 2, 2, 2⟩,
  ⟨-492609746253500066147, -492609746253500066146, 2, 3, 0⟩,
  ⟨-1839574017499077910967, -1839574017499077910966, 2, 3, 1⟩,
  ⟨-303590361625973639118, -303590361625973639117, 2, 4, 0⟩,
  ⟨13529242601707663397, 13529242601707663398, 3, 0, 0⟩,
  ⟨76028372260481672784, 76028372260481672785, 3, 0, 1⟩,
  ⟨-8519120582717046271, -8519120582717046270, 3, 0, 2⟩,
  ⟨-243190105051673478351, -243190105051673478350, 3, 0, 3⟩,
  ⟨-311691226567615768751, -311691226567615768750, 3, 1, 0⟩,
  ⟨83623816065798756943, 83623816065798756944, 3, 1, 1⟩,
  ⟨2615384853227006955099, 2615384853227006955100, 3, 1, 2⟩,
  ⟨-333760902723203137830, -333760902723203137829, 3, 2, 0⟩,
  ⟨-965685699602499561748, -965685699602499561747, 3, 2, 1⟩,
  ⟨2555767144503745967530, 2555767144503745967531, 3, 3, 0⟩,
  ⟨55700590964230005728, 55700590964230005729, 4, 0, 0⟩,
  ⟨-31363701556987265280, -31363701556987265279, 4, 0, 1⟩,
  ⟨-247027450221821636705, -247027450221821636704, 4, 0, 2⟩,
  ⟨-166880451361601568915, -166880451361601568914, 4, 1, 0⟩,
  ⟨-482842849801249780874, -482842849801249780873, 4, 1, 1⟩,
  ⟨-342827997284490070933, -342827997284490070932, 4, 2, 0⟩,
  ⟨-49260974625350006615, -49260974625350006614, 5, 0, 0⟩,
  ⟨-183957401749907791097, -183957401749907791096, 5, 0, 1⟩,
  ⟨766730143351123790259, 766730143351123790260, 5, 1, 0⟩,
  ⟨-20239357441731575942, -20239357441731575941, 6, 0, 0⟩]
def Z2tt : List ZU := [
  ⟨588978635879080505, 588978635879080506, 0, 0, 0⟩,
  ⟨-17443565554421288347, -17443565554421288346, 0, 0, 1⟩,
  ⟨-30734108710715560481, -30734108710715560480, 0, 0, 2⟩,
  ⟨-15997161742148989103, -15997161742148989102, 0, 0, 3⟩,
  ⟨164933385567008342841, 164933385567008342842, 0, 0, 4⟩,
  ⟨-75695980995097699372, -75695980995097699371, 0, 0, 5⟩,
  ⟨-212733386275097632745, -212733386275097632744, 0, 0, 6⟩,
  ⟨390537693572634602, 390537693572634603, 0, 1, 0⟩,
  ⟨-3379168282186740990, -3379168282186740989, 0, 1, 1⟩,
  ⟨-12952812958780658072, -12952812958780658071, 0, 1, 2⟩,
  ⟨-31205641900349437481, -31205641900349437480, 0, 1, 3⟩,
  ⟨37654146369685383855, 37654146369685383856, 0, 1, 4⟩,
  ⟨196920402314112676014, 196920402314112676015, 0, 1, 5⟩,
  ⟨-10967209517013394704, -10967209517013394703, 0, 2, 0⟩,
  ⟨-50748306093719621576, -50748306093719621575, 0, 2, 1⟩,
  ⟨408006127762869225483, 408006127762869225484, 0, 2, 2⟩,
  ⟨-214784038342612306738, -214784038342612306737, 0, 2, 3⟩,
  ⟨-1200994271387717807759, -1200994271387717807758, 0, 2, 4⟩,
  ⟨-1346533739226149596, -1346533739226149595, 0, 3, 0⟩,
  ⟨120284738856527705804, 120284738856527705805, 0, 3, 1⟩,
  ⟨-167587486462199141964, -167587486462199141963, 0, 3, 2⟩,
  ⟨131429894817924348034, 131429894817924348035, 0, 3, 3⟩,
  ⟨25122105578556435546, 25122105578556435547, 0, 4, 0⟩,
  ⟨-13904249417817935688, -13904249417817935687, 0, 4, 1⟩,
  ⟨-289975199785339212304, -289975199785339212303, 0, 4, 2⟩,
  ⟨157952639612797912, 157952639612797913, 0, 5, 0⟩,
  ⟨-339635721572914073656, -339635721572914073655, 0, 5, 1⟩,
  ⟨-876238988804042375, -876238988804042374, 0, 6, 0⟩,
  ⟨390537693572634602, 390537693572634603, 1, 0, 0⟩,
  ⟨-3379168282186740990, -3379168282186740989, 1, 0, 1⟩,
  ⟨-12952812958780658072, -12952812958780658071, 1, 0, 2⟩,
  ⟨-31205641900349437481, -31205641900349437480, 1, 0, 3⟩,
  ⟨37654146369685383855, 37654146369685383856, 1, 0, 4⟩,
  ⟨196920402314112676014, 196920402314112676015, 1, 0, 5⟩,
  ⟨42789458985487421734, 42789458985487421735, 1, 1, 0⟩,
  ⟨-4878102975767555715, -4878102975767555714, 1, 1, 1⟩,
  ⟨-433934556655252011734, -433934556655252011733, 1, 1, 2⟩,
  ⟨34757345656724366211, 34757345656724366212, 1, 1, 3⟩,
  ⟨1303051372374031578337, 1303051372374031578338, 1, 1, 4⟩,
  ⟨10790637241723997570, 10790637241723997571, 1, 2, 0⟩,
  ⟨82819955280784447500, 82819955280784447501, 1, 2, 1⟩,
  ⟨-79724369836691376306, -79724369836691376305, 1, 2, 2⟩,
  ⟨-105799884824574900730, -105799884824574900729, 1, 2, 3⟩,
  ⟨-171885054908251396279, -171885054908251396278, 1, 3, 0⟩,
  ⟨18995686390242169176, 18995686390242169177, 1, 3, 1⟩,
  ⟨2530362982322178671321, 2530362982322178671322, 1, 3, 2⟩,
  ⟨-57450027243365838264, -57450027243365838263, 1, 4, 0⟩,
  ⟨-239529239753197681315, -239529239753197681314, 1, 4, 1⟩,
  ⟨422977768991735010467, 422977768991735010468, 1, 5, 0⟩,
  ⟨-10967209517013394704, -10967209517013394703, 2, 0, 0⟩,
  ⟨-50748306093719621576, -50748306093719621575, 2, 0, 1⟩,
  ⟨408006127762869225483, 408006127762869225484, 2, 0, 2⟩,
  ⟨-214784038342612306738, -214784038342612306737, 2, 0, 3⟩,
  ⟨-1200994271387717807759, -1200994271387717807758, 2, 0, 4⟩,
  ⟨10790637241723997570, 10790637241723997571, 2, 1, 0⟩,
  ⟨82819955280784447500, 82819955280784447501, 2, 1, 1⟩,
  ⟨-79724369836691376306, -79724369836691376305, 2, 1, 2⟩,
  ⟨-105799884824574900730, -105799884824574900729, 2, 1, 3⟩,
  ⟨135128950875033424299, 135128950875033424300, 2, 2, 0⟩,
  ⟨-44964170753814815646, -44964170753814815645, 2, 2, 1⟩,
  ⟨-2102016235425071646792, -2102016235425071646791, 2, 2, 2⟩,
  ⟨-8519120582717046271, -8519120582717046270, 2, 3, 0⟩,
  ⟨-729570315155020435052, -729570315155020435051, 2, 3, 1⟩,
  ⟨-247027450221821636705, -247027450221821636704, 2, 4, 0⟩,
  ⟨-1346533739226149596, -1346533739226149595, 3, 0, 0⟩,
  ⟨120284738856527705804, 120284738856527705805, 3, 0, 1⟩,
  ⟨-167587486462199141964, -167587486462199141963, 3, 0, 2⟩,
  ⟨131429894817924348034, 131429894817924348035, 3, 0, 3⟩,
  ⟨-171885054908251396279, -171885054908251396278, 3, 1, 0⟩,
  ⟨18995686390242169176, 18995686390242169177, 3, 1, 1⟩,
  ⟨2530362982322178671321, 2530362982322178671322, 3, 1, 2⟩,
  ⟨-8519120582717046271, -8519120582717046270, 3, 2, 0⟩,
  ⟨-729570315155020435052, -729570315155020435051, 3, 2, 1⟩,
  ⟨871794951075668985033, 871794951075668985034, 3, 3, 0⟩,
  ⟨25122105578556435546, 25122105578556435547, 4, 0, 0⟩,
  ⟨-13904249417817935688, -13904249417817935687, 4, 0, 1⟩,
  ⟨-289975199785339212304, -289975199785339212303, 4, 0, 2⟩,
  ⟨-57450027243365838264, -57450027243365838263, 4, 1, 0⟩,
  ⟨-239529239753197681315, -239529239753197681314, 4, 1, 1⟩,
  ⟨-247027450221821636705, -247027450221821636704, 4, 2, 0⟩,
  ⟨157952639612797912, 157952639612797913, 5, 0, 0⟩,
  ⟨-339635721572914073656, -339635721572914073655, 5, 0, 1⟩,
  ⟨422977768991735010467, 422977768991735010468, 5, 1, 0⟩,
  ⟨-876238988804042375, -876238988804042374, 6, 0, 0⟩]
def Z3uuu : List ZU := [
  ⟨-104110521419231898, -104110521419231897, 0, 0, 0⟩,
  ⟨-20687546730452954061, -20687546730452954060, 0, 0, 1⟩,
  ⟨-4039601217678448787, -4039601217678448786, 0, 0, 2⟩,
  ⟨120284738856527705804, 120284738856527705805, 0, 0, 3⟩,
  ⟨-83793743231099570982, -83793743231099570981, 0, 0, 4⟩,
  ⟨39428968445377304410, 39428968445377304411, 0, 0, 5⟩,
  ⟨95508061090881325775, 95508061090881325776, 0, 1, 0⟩,
  ⟨-2757384991498502715, -2757384991498502714, 0, 1, 1⟩,
  ⟨-515655164724754188836, -515655164724754188835, 0, 1, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 0, 1, 3⟩,
  ⟨1265181491161089335660, 1265181491161089335661, 0, 1, 4⟩,
  ⟨40587727805122990193, 40587727805122990194, 0, 2, 0⟩,
  ⟨228085116781445018353, 228085116781445018354, 0, 2, 1⟩,
  ⟨-25557361748151138812, -25557361748151138811, 0, 2, 2⟩,
  ⟨-729570315155020435052, -729570315155020435051, 0, 2, 3⟩,
  ⟨-311691226567615768751, -311691226567615768750, 0, 3, 0⟩,
  ⟨83623816065798756943, 83623816065798756944, 0, 3, 1⟩,
  ⟨2615384853227006955099, 2615384853227006955100, 0, 3, 2⟩,
  ⟨-166880451361601568915, -166880451361601568914, 0, 4, 0⟩,
  ⟨-482842849801249780874, -482842849801249780873, 0, 4, 1⟩,
  ⟨766730143351123790259, 766730143351123790260, 0, 5, 0⟩,
  ⟨-23485810479602177051, -23485810479602177050, 1, 0, 0⟩,
  ⟨-334036943875780789061, -334036943875780789060, 1, 0, 1⟩,
  ⟨301465266942677226554, 301465266942677226555, 1, 0, 2⟩,
  ⟨-55616997671271742751, -55616997671271742750, 1, 0, 3⟩,
  ⟨-579950399570678424607, -579950399570678424606, 1, 0, 4⟩,
  ⟨152911216175580852238, 152911216175580852239, 1, 1, 0⟩,
  ⟨486000783206051720390, 486000783206051720391, 1, 1, 1⟩,
  ⟨-689400326920390059164, -689400326920390059163, 1, 1, 2⟩,
  ⟨-958116959012790725260, -958116959012790725259, 1, 1, 3⟩,
  ⟨668407091570760068743, 668407091570760068744, 1, 2, 0⟩,
  ⟨-376364418683847183359, -376364418683847183358, 1, 2, 1⟩,
  ⟨-2964329402661859640457, -2964329402661859640456, 1, 2, 2⟩,
  ⟨-667521805446406275659, -667521805446406275658, 1, 3, 0⟩,
  ⟨-1931371399204999123495, -1931371399204999123494, 1, 3, 1⟩,
  ⟨-685655994568980141865, -685655994568980141864, 1, 4, 0⟩,
  ⟨-64503082294313489551, -64503082294313489550, 2, 0, 0⟩,
  ⟨1485836848832990506621, 1485836848832990506622, 2, 0, 1⟩,
  ⟨4738579188383937370, 4738579188383937371, 2, 0, 2⟩,
  ⟨-3396357215729140736556, -3396357215729140736555, 2, 0, 3⟩,
  ⟨-933592473820575513991, -933592473820575513990, 2, 1, 0⟩,
  ⟨-1096488655963508774846, -1096488655963508774845, 2, 1, 1⟩,
  ⟨12689333069752050314023, 12689333069752050314024, 2, 1, 2⟩,
  ⟨-1477829238760500198441, -1477829238760500198440, 2, 2, 0⟩,
  ⟨-5518722052497233732899, -5518722052497233732898, 2, 2, 1⟩,
  ⟨7667301433511237902592, 7667301433511237902593, 2, 3, 0⟩,
  ⟨322255299338475990162, 322255299338475990163, 3, 0, 0⟩,
  ⟨288522519168749325502, 288522519168749325503, 3, 0, 1⟩,
  ⟨-52574339328242542464, -52574339328242542463, 3, 0, 2⟩,
  ⟨-3580429218025262980193, -3580429218025262980192, 3, 1, 0⟩,
  ⟨-1214361446503894556470, -1214361446503894556469, 3, 2, 0⟩,
  ⟨703510409829059446602, 703510409829059446603, 4, 0, 0⟩,
  ⟨-8290474940666247202133, -8290474940666247202132, 4, 0, 1⟩,
  ⟨12725573432431957184576, 12725573432431957184577, 4, 1, 0⟩,
  ⟨-1706291546995463680956, -1706291546995463680955, 5, 0, 0⟩]
def Z3uuv : List ZU := [
  ⟨-1194067183996068981, -1194067183996068980, 0, 0, 0⟩,
  ⟨-7151082147085393245, -7151082147085393244, 0, 0, 1⟩,
  ⟨10790637241723997570, 10790637241723997571, 0, 0, 2⟩,
  ⟨27606651760261482500, 27606651760261482501, 0, 0, 3⟩,
  ⟨-13287394972781896051, -13287394972781896050, 0, 0, 4⟩,
  ⟨-10579988482457490073, -10579988482457490072, 0, 0, 5⟩,
  ⟨-29321180370755379891, -29321180370755379890, 0, 1, 0⟩,
  ⟨-74694592974302634750, -74694592974302634749, 0, 1, 1⟩,
  ⟨270257901750066848599, 270257901750066848600, 0, 1, 2⟩,
  ⟨-29976113835876543764, -29976113835876543763, 0, 1, 3⟩,
  ⟨-700672078475023882264, -700672078475023882263, 0, 1, 4⟩,
  ⟨40587727805122990193, 40587727805122990194, 0, 2, 0⟩,
  ⟨228085116781445018353, 228085116781445018354, 0, 2, 1⟩,
  ⟨-25557361748151138812, -25557361748151138811, 0, 2, 2⟩,
  ⟨-729570315155020435052, -729570315155020435051, 0, 2, 3⟩,
  ⟨222802363856920022914, 222802363856920022915, 0, 3, 0⟩,
  ⟨-125454806227949061120, -125454806227949061119, 0, 3, 1⟩,
  ⟨-988109800887286546819, -988109800887286546818, 0, 3, 2⟩,
  ⟨-246304873126750033074, -246304873126750033073, 0, 4, 0⟩,
  ⟨-919787008749538955484, -919787008749538955483, 0, 4, 1⟩,
  ⟨-121436144650389455647, -121436144650389455646, 0, 5, 0⟩,
  ⟨95508061090881325775, 95508061090881325776, 1, 0, 0⟩,
  ⟨-2757384991498502715, -2757384991498502714, 1, 0, 1⟩,
  ⟨-515655164724754188836, -515655164724754188835, 1, 0, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 1, 0, 3⟩,
  ⟨1265181491161089335660, 1265181491161089335661, 1, 0, 4⟩,
  ⟨81175455610245980386, 81175455610245980387, 1, 1, 0⟩,
  ⟨456170233562890036706, 456170233562890036707, 1, 1, 1⟩,
  ⟨-51114723496302277623, -51114723496302277622, 1, 1, 2⟩,
  ⟨-1459140630310040870103, -1459140630310040870102, 1, 1, 3⟩,
  ⟨-935073679702847306251, -935073679702847306250, 1, 2, 0⟩,
  ⟨250871448197396270831, 250871448197396270832, 1, 2, 1⟩,
  ⟨7846154559681020865297, 7846154559681020865298, 1, 2, 2⟩,
  ⟨-667521805446406275659, -667521805446406275658, 1, 3, 0⟩,
  ⟨-1931371399204999123495, -1931371399204999123494, 1, 3, 1⟩,
  ⟨3833650716755618951296, 3833650716755618951297, 1, 4, 0⟩,
  ⟨76455608087790426119, 76455608087790426120, 2, 0, 0⟩,
  ⟨243000391603025860195, 243000391603025860196, 2, 0, 1⟩,
  ⟨-344700163460195029582, -344700163460195029581, 2, 0, 2⟩,
  ⟨-479058479506395362630, -479058479506395362629, 2, 0, 3⟩,
  ⟨668407091570760068743, 668407091570760068744, 2, 1, 0⟩,
  ⟨-376364418683847183359, -376364418683847183358, 2, 1, 1⟩,
  ⟨-2964329402661859640457, -2964329402661859640456, 2, 1, 2⟩,
  ⟨-1001282708169609413489, -1001282708169609413488, 2, 2, 0⟩,
  ⟨-2897057098807498685242, -2897057098807498685241, 2, 2, 1⟩,
  ⟨-1371311989137960283730, -1371311989137960283729, 2, 3, 0⟩,
  ⟨-311197491273525171331, -311197491273525171330, 3, 0, 0⟩,
  ⟨-365496218654502924949, -365496218654502924948, 3, 0, 1⟩,
  ⟨4229777689917350104674, 4229777689917350104675, 3, 0, 2⟩,
  ⟨-985219492507000132294, -985219492507000132293, 3, 1, 0⟩,
  ⟨-3679148034998155821933, -3679148034998155821932, 3, 1, 1⟩,
  ⟨7667301433511237902592, 7667301433511237902593, 3, 2, 0⟩,
  ⟨-895107304506315745049, -895107304506315745048, 4, 0, 0⟩,
  ⟨-607180723251947278235, -607180723251947278234, 4, 1, 0⟩,
  ⟨2545114686486391436915, 2545114686486391436916, 5, 0, 0⟩]
def Z3uut : List ZU := [
  ⟨-16547972110999678107, -16547972110999678106, 0, 0, 0⟩,
  ⟨-21934419034026789407, -21934419034026789406, 0, 0, 1⟩,
  ⟨-50748306093719621576, -50748306093719621575, 0, 0, 2⟩,
  ⟨272004085175246150322, 272004085175246150323, 0, 0, 3⟩,
  ⟨-107392019171306153369, -107392019171306153368, 0, 0, 4⟩,
  ⟨-480397708555087123104, -480397708555087123103, 0, 0, 5⟩,
  ⟨-7151082147085393245, -7151082147085393244, 0, 1, 0⟩,
  ⟨21581274483447995140, 21581274483447995141, 0, 1, 1⟩,
  ⟨82819955280784447500, 82819955280784447501, 0, 1, 2⟩,
  ⟨-53149579891127584204, -53149579891127584203, 0, 1, 3⟩,
  ⟨-52899942412287450365, -52899942412287450364, 0, 1, 4⟩,
  ⟨-37347296487151317375, -37347296487151317374, 0, 2, 0⟩,
  ⟨270257901750066848599, 270257901750066848600, 0, 2, 1⟩,
  ⟨-44964170753814815646, -44964170753814815645, 0, 2, 2⟩,
  ⟨-1401344156950047764528, -1401344156950047764527, 0, 2, 3⟩,
  ⟨76028372260481672784, 76028372260481672785, 0, 3, 0⟩,
  ⟨-17038241165434092541, -17038241165434092540, 0, 3, 1⟩,
  ⟨-729570315155020435052, -729570315155020435051, 0, 3, 2⟩,
  ⟨-31363701556987265280, -31363701556987265279, 0, 4, 0⟩,
  ⟨-494054900443643273410, -494054900443643273409, 0, 4, 1⟩,
  ⟨-183957401749907791097, -183957401749907791096, 0, 5, 0⟩,
  ⟨-20687546730452954061, -20687546730452954060, 1, 0, 0⟩,
  ⟨-8079202435356897573, -8079202435356897572, 1, 0, 1⟩,
  ⟨360854216569583117412, 360854216569583117413, 1, 0, 2⟩,
  ⟨-335174972924398283927, -335174972924398283926, 1, 0, 3⟩,
  ⟨197144842226886522051, 197144842226886522052, 1, 0, 4⟩,
  ⟨-2757384991498502715, -2757384991498502714, 1, 1, 0⟩,
  ⟨-1031310329449508377671, -1031310329449508377670, 1, 1, 1⟩,
  ⟨56987059170726507528, 56987059170726507529, 1, 1, 2⟩,
  ⟨5060725964644357342642, 5060725964644357342643, 1, 1, 3⟩,
  ⟨228085116781445018353, 228085116781445018354, 1, 2, 0⟩,
  ⟨-51114723496302277623, -51114723496302277622, 1, 2, 1⟩,
  ⟨-2188710945465061305154, -2188710945465061305153, 1, 2, 2⟩,
  ⟨83623816065798756943, 83623816065798756944, 1, 3, 0⟩,
  ⟨5230769706454013910198, 5230769706454013910199, 1, 3, 1⟩,
  ⟨-482842849801249780874, -482842849801249780873, 1, 4, 0⟩,
  ⟨-167018471937890394531, -167018471937890394530, 2, 0, 0⟩,
  ⟨301465266942677226554, 301465266942677226555, 2, 0, 1⟩,
  ⟨-83425496506907614127, -83425496506907614126, 2, 0, 2⟩,
  ⟨-1159900799141356849214, -1159900799141356849213, 2, 0, 3⟩,
  ⟨243000391603025860195, 243000391603025860196, 2, 1, 0⟩,
  ⟨-689400326920390059164, -689400326920390059163, 2, 1, 1⟩,
  ⟨-1437175438519186087889, -1437175438519186087888, 2, 1, 2⟩,
  ⟨-188182209341923591680, -188182209341923591679, 2, 2, 0⟩,
  ⟨-2964329402661859640457, -2964329402661859640456, 2, 2, 1⟩,
  ⟨-965685699602499561748, -965685699602499561747, 2, 3, 0⟩,
  ⟨495278949610996835540, 495278949610996835541, 3, 0, 0⟩,
  ⟨3159052792255958247, 3159052792255958248, 3, 0, 1⟩,
  ⟨-3396357215729140736556, -3396357215729140736555, 3, 0, 2⟩,
  ⟨-365496218654502924949, -365496218654502924948, 3, 1, 0⟩,
  ⟨8459555379834700209348, 8459555379834700209349, 3, 1, 1⟩,
  ⟨-1839574017499077910967, -1839574017499077910966, 3, 2, 0⟩,
  ⟨72130629792187331375, 72130629792187331376, 4, 0, 0⟩,
  ⟨-26287169664121271232, -26287169664121271231, 4, 0, 1⟩,
  ⟨-1658094988133249440427, -1658094988133249440426, 5, 0, 0⟩]
def Z3vvu : List ZU := [
  ⟨-1194067183996068981, -1194067183996068980, 0, 0, 0⟩,
  ⟨-7151082147085393245, -7151082147085393244, 0, 0, 1⟩,
  ⟨10790637241723997570, 10790637241723997571, 0, 0, 2⟩,
  ⟨27606651760261482500, 27606651760261482501, 0, 0, 3⟩,
  ⟨-13287394972781896051, -13287394972781896050, 0, 0, 4⟩,
  ⟨-10579988482457490073, -10579988482457490072, 0, 0, 5⟩,
  ⟨95508061090881325775, 95508061090881325776, 0, 1, 0⟩,
  ⟨-2757384991498502715, -2757384991498502714, 0, 1, 1⟩,
  ⟨-515655164724754188836, -515655164724754188835, 0, 1, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 0, 1, 3⟩,
  ⟨1265181491161089335660, 1265181491161089335661, 0, 1, 4⟩,
  ⟨76455608087790426119, 76455608087790426120, 0, 2, 0⟩,
  ⟨243000391603025860195, 243000391603025860196, 0, 2, 1⟩,
  ⟨-344700163460195029582, -344700163460195029581, 0, 2, 2⟩,
  ⟨-479058479506395362630, -479058479506395362629, 0, 2, 3⟩,
  ⟨-311197491273525171331, -311197491273525171330, 0, 3, 0⟩,
  ⟨-365496218654502924949, -365496218654502924948, 0, 3, 1⟩,
  ⟨4229777689917350104674, 4229777689917350104675, 0, 3, 2⟩,
  ⟨-895107304506315745049, -895107304506315745048, 0, 4, 0⟩,
  ⟨2545114686486391436915, 2545114686486391436916, 0, 5, 0⟩,
  ⟨-29321180370755379891, -29321180370755379890, 1, 0, 0⟩,
  ⟨-74694592974302634750, -74694592974302634749, 1, 0, 1⟩,
  ⟨270257901750066848599, 270257901750066848600, 1, 0, 2⟩,
  ⟨-29976113835876543764, -29976113835876543763, 1, 0, 3⟩,
  ⟨-700672078475023882264, -700672078475023882263, 1, 0, 4⟩,
  ⟨81175455610245980386, 81175455610245980387, 1, 1, 0⟩,
  ⟨456170233562890036706, 456170233562890036707, 1, 1, 1⟩,
  ⟨-51114723496302277623, -51114723496302277622, 1, 1, 2⟩,
  ⟨-1459140630310040870103, -1459140630310040870102, 1, 1, 3⟩,
  ⟨668407091570760068743, 668407091570760068744, 1, 2, 0⟩,
  ⟨-376364418683847183359, -376364418683847183358, 1, 2, 1⟩,
  ⟨-2964329402661859640457, -2964329402661859640456, 1, 2, 2⟩,
  ⟨-985219492507000132294, -985219492507000132293, 1, 3, 0⟩,
  ⟨-3679148034998155821933, -3679148034998155821932, 1, 3, 1⟩,
  ⟨-607180723251947278235, -607180723251947278234, 1, 4, 0⟩,
  ⟨40587727805122990193, 40587727805122990194, 2, 0, 0⟩,
  ⟨228085116781445018353, 228085116781445018354, 2, 0, 1⟩,
  ⟨-25557361748151138812, -25557361748151138811, 2, 0, 2⟩,
  ⟨-729570315155020435052, -729570315155020435051, 2, 0, 3⟩,
  ⟨-935073679702847306251, -935073679702847306250, 2, 1, 0⟩,
  ⟨250871448197396270831, 250871448197396270832, 2, 1, 1⟩,
  ⟨7846154559681020865297, 7846154559681020865298, 2, 1, 2⟩,
  ⟨-1001282708169609413489, -1001282708169609413488, 2, 2, 0⟩,
  ⟨-2897057098807498685242, -2897057098807498685241, 2, 2, 1⟩,
  ⟨7667301433511237902592, 7667301433511237902593, 2, 3, 0⟩,
  ⟨222802363856920022914, 222802363856920022915, 3, 0, 0⟩,
  ⟨-125454806227949061120, -125454806227949061119, 3, 0, 1⟩,
  ⟨-988109800887286546819, -988109800887286546818, 3, 0, 2⟩,
  ⟨-667521805446406275659, -667521805446406275658, 3, 1, 0⟩,
  ⟨-1931371399204999123495, -1931371399204999123494, 3, 1, 1⟩,
  ⟨-1371311989137960283730, -1371311989137960283729, 3, 2, 0⟩,
  ⟨-246304873126750033074, -246304873126750033073, 4, 0, 0⟩,
  ⟨-919787008749538955484, -919787008749538955483, 4, 0, 1⟩,
  ⟨3833650716755618951296, 3833650716755618951297, 4, 1, 0⟩,
  ⟨-121436144650389455647, -121436144650389455646, 5, 0, 0⟩]
def Z3vvv : List ZU := [
  ⟨-104110521419231898, -104110521419231897, 0, 0, 0⟩,
  ⟨-20687546730452954061, -20687546730452954060, 0, 0, 1⟩,
  ⟨-4039601217678448787, -4039601217678448786, 0, 0, 2⟩,
  ⟨120284738856527705804, 120284738856527705805, 0, 0, 3⟩,
  ⟨-83793743231099570982, -83793743231099570981, 0, 0, 4⟩,
  ⟨39428968445377304410, 39428968445377304411, 0, 0, 5⟩,
  ⟨-23485810479602177051, -23485810479602177050, 0, 1, 0⟩,
  ⟨-334036943875780789061, -334036943875780789060, 0, 1, 1⟩,
  ⟨301465266942677226554, 301465266942677226555, 0, 1, 2⟩,
  ⟨-55616997671271742751, -55616997671271742750, 0, 1, 3⟩,
  ⟨-579950399570678424607, -579950399570678424606, 0, 1, 4⟩,
  ⟨-64503082294313489551, -64503082294313489550, 0, 2, 0⟩,
  ⟨1485836848832990506621, 1485836848832990506622, 0, 2, 1⟩,
  ⟨4738579188383937370, 4738579188383937371, 0, 2, 2⟩,
  ⟨-3396357215729140736556, -3396357215729140736555, 0, 2, 3⟩,
  ⟨322255299338475990162, 322255299338475990163, 0, 3, 0⟩,
  ⟨288522519168749325502, 288522519168749325503, 0, 3, 1⟩,
  ⟨-52574339328242542464, -52574339328242542463, 0, 3, 2⟩,
  ⟨703510409829059446602, 703510409829059446603, 0, 4, 0⟩,
  ⟨-8290474940666247202133, -8290474940666247202132, 0, 4, 1⟩,
  ⟨-1706291546995463680956, -1706291546995463680955, 0, 5, 0⟩,
  ⟨95508061090881325775, 95508061090881325776, 1, 0, 0⟩,
  ⟨-2757384991498502715, -2757384991498502714, 1, 0, 1⟩,
  ⟨-515655164724754188836, -515655164724754188835, 1, 0, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 1, 0, 3⟩,
  ⟨1265181491161089335660, 1265181491161089335661, 1, 0, 4⟩,
  ⟨152911216175580852238, 152911216175580852239, 1, 1, 0⟩,
  ⟨486000783206051720390, 486000783206051720391, 1, 1, 1⟩,
  ⟨-689400326920390059164, -689400326920390059163, 1, 1, 2⟩,
  ⟨-958116959012790725260, -958116959012790725259, 1, 1, 3⟩,
  ⟨-933592473820575513991, -933592473820575513990, 1, 2, 0⟩,
  ⟨-1096488655963508774846, -1096488655963508774845, 1, 2, 1⟩,
  ⟨12689333069752050314023, 12689333069752050314024, 1, 2, 2⟩,
  ⟨-3580429218025262980193, -3580429218025262980192, 1, 3, 0⟩,
  ⟨12725573432431957184576, 12725573432431957184577, 1, 4, 0⟩,
  ⟨40587727805122990193, 40587727805122990194, 2, 0, 0⟩,
  ⟨228085116781445018353, 228085116781445018354, 2, 0, 1⟩,
  ⟨-25557361748151138812, -25557361748151138811, 2, 0, 2⟩,
  ⟨-729570315155020435052, -729570315155020435051, 2, 0, 3⟩,
  ⟨668407091570760068743, 668407091570760068744, 2, 1, 0⟩,
  ⟨-376364418683847183359, -376364418683847183358, 2, 1, 1⟩,
  ⟨-2964329402661859640457, -2964329402661859640456, 2, 1, 2⟩,
  ⟨-1477829238760500198441, -1477829238760500198440, 2, 2, 0⟩,
  ⟨-5518722052497233732899, -5518722052497233732898, 2, 2, 1⟩,
  ⟨-1214361446503894556470, -1214361446503894556469, 2, 3, 0⟩,
  ⟨-311691226567615768751, -311691226567615768750, 3, 0, 0⟩,
  ⟨83623816065798756943, 83623816065798756944, 3, 0, 1⟩,
  ⟨2615384853227006955099, 2615384853227006955100, 3, 0, 2⟩,
  ⟨-667521805446406275659, -667521805446406275658, 3, 1, 0⟩,
  ⟨-1931371399204999123495, -1931371399204999123494, 3, 1, 1⟩,
  ⟨7667301433511237902592, 7667301433511237902593, 3, 2, 0⟩,
  ⟨-166880451361601568915, -166880451361601568914, 4, 0, 0⟩,
  ⟨-482842849801249780874, -482842849801249780873, 4, 0, 1⟩,
  ⟨-685655994568980141865, -685655994568980141864, 4, 1, 0⟩,
  ⟨766730143351123790259, 766730143351123790260, 5, 0, 0⟩]
def Z3vvt : List ZU := [
  ⟨-16547972110999678107, -16547972110999678106, 0, 0, 0⟩,
  ⟨-21934419034026789407, -21934419034026789406, 0, 0, 1⟩,
  ⟨-50748306093719621576, -50748306093719621575, 0, 0, 2⟩,
  ⟨272004085175246150322, 272004085175246150323, 0, 0, 3⟩,
  ⟨-107392019171306153369, -107392019171306153368, 0, 0, 4⟩,
  ⟨-480397708555087123104, -480397708555087123103, 0, 0, 5⟩,
  ⟨-20687546730452954061, -20687546730452954060, 0, 1, 0⟩,
  ⟨-8079202435356897573, -8079202435356897572, 0, 1, 1⟩,
  ⟨360854216569583117412, 360854216569583117413, 0, 1, 2⟩,
  ⟨-335174972924398283927, -335174972924398283926, 0, 1, 3⟩,
  ⟨197144842226886522051, 197144842226886522052, 0, 1, 4⟩,
  ⟨-167018471937890394531, -167018471937890394530, 0, 2, 0⟩,
  ⟨301465266942677226554, 301465266942677226555, 0, 2, 1⟩,
  ⟨-83425496506907614127, -83425496506907614126, 0, 2, 2⟩,
  ⟨-1159900799141356849214, -1159900799141356849213, 0, 2, 3⟩,
  ⟨495278949610996835540, 495278949610996835541, 0, 3, 0⟩,
  ⟨3159052792255958247, 3159052792255958248, 0, 3, 1⟩,
  ⟨-3396357215729140736556, -3396357215729140736555, 0, 3, 2⟩,
  ⟨72130629792187331375, 72130629792187331376, 0, 4, 0⟩,
  ⟨-26287169664121271232, -26287169664121271231, 0, 4, 1⟩,
  ⟨-1658094988133249440427, -1658094988133249440426, 0, 5, 0⟩,
  ⟨-7151082147085393245, -7151082147085393244, 1, 0, 0⟩,
  ⟨21581274483447995140, 21581274483447995141, 1, 0, 1⟩,
  ⟨82819955280784447500, 82819955280784447501, 1, 0, 2⟩,
  ⟨-53149579891127584204, -53149579891127584203, 1, 0, 3⟩,
  ⟨-52899942412287450365, -52899942412287450364, 1, 0, 4⟩,
  ⟨-2757384991498502715, -2757384991498502714, 1, 1, 0⟩,
  ⟨-1031310329449508377671, -1031310329449508377670, 1, 1, 1⟩,
  ⟨56987059170726507528, 56987059170726507529, 1, 1, 2⟩,
  ⟨5060725964644357342642, 5060725964644357342643, 1, 1, 3⟩,
  ⟨243000391603025860195, 243000391603025860196, 1, 2, 0⟩,
  ⟨-689400326920390059164, -689400326920390059163, 1, 2, 1⟩,
  ⟨-1437175438519186087889, -1437175438519186087888, 1, 2, 2⟩,
  ⟨-365496218654502924949, -365496218654502924948, 1, 3, 0⟩,
  ⟨8459555379834700209348, 8459555379834700209349, 1, 3, 1⟩,
  ⟨-37347296487151317375, -37347296487151317374, 2, 0, 0⟩,
  ⟨270257901750066848599, 270257901750066848600, 2, 0, 1⟩,
  ⟨-44964170753814815646, -44964170753814815645, 2, 0, 2⟩,
  ⟨-1401344156950047764528, -1401344156950047764527, 2, 0, 3⟩,
  ⟨228085116781445018353, 228085116781445018354, 2, 1, 0⟩,
  ⟨-51114723496302277623, -51114723496302277622, 2, 1, 1⟩,
  ⟨-2188710945465061305154, -2188710945465061305153, 2, 1, 2⟩,
  ⟨-188182209341923591680, -188182209341923591679, 2, 2, 0⟩,
  ⟨-2964329402661859640457, -2964329402661859640456, 2, 2, 1⟩,
  ⟨-1839574017499077910967, -1839574017499077910966, 2, 3, 0⟩,
  ⟨76028372260481672784, 76028372260481672785, 3, 0, 0⟩,
  ⟨-17038241165434092541, -17038241165434092540, 3, 0, 1⟩,
  ⟨-729570315155020435052, -729570315155020435051, 3, 0, 2⟩,
  ⟨83623816065798756943, 83623816065798756944, 3, 1, 0⟩,
  ⟨5230769706454013910198, 5230769706454013910199, 3, 1, 1⟩,
  ⟨-965685699602499561748, -965685699602499561747, 3, 2, 0⟩,
  ⟨-31363701556987265280, -31363701556987265279, 4, 0, 0⟩,
  ⟨-494054900443643273410, -494054900443643273409, 4, 0, 1⟩,
  ⟨-482842849801249780874, -482842849801249780873, 4, 1, 0⟩,
  ⟨-183957401749907791097, -183957401749907791096, 5, 0, 0⟩]
def Z3ttu : List ZU := [
  ⟨390537693572634602, 390537693572634603, 0, 0, 0⟩,
  ⟨-3379168282186740990, -3379168282186740989, 0, 0, 1⟩,
  ⟨-12952812958780658072, -12952812958780658071, 0, 0, 2⟩,
  ⟨-31205641900349437481, -31205641900349437480, 0, 0, 3⟩,
  ⟨37654146369685383855, 37654146369685383856, 0, 0, 4⟩,
  ⟨196920402314112676014, 196920402314112676015, 0, 0, 5⟩,
  ⟨42789458985487421734, 42789458985487421735, 0, 1, 0⟩,
  ⟨-4878102975767555715, -4878102975767555714, 0, 1, 1⟩,
  ⟨-433934556655252011734, -433934556655252011733, 0, 1, 2⟩,
  ⟨34757345656724366211, 34757345656724366212, 0, 1, 3⟩,
  ⟨1303051372374031578337, 1303051372374031578338, 0, 1, 4⟩,
  ⟨10790637241723997570, 10790637241723997571, 0, 2, 0⟩,
  ⟨82819955280784447500, 82819955280784447501, 0, 2, 1⟩,
  ⟨-79724369836691376306, -79724369836691376305, 0, 2, 2⟩,
  ⟨-105799884824574900730, -105799884824574900729, 0, 2, 3⟩,
  ⟨-171885054908251396279, -171885054908251396278, 0, 3, 0⟩,
  ⟨18995686390242169176, 18995686390242169177, 0, 3, 1⟩,
  ⟨2530362982322178671321, 2530362982322178671322, 0, 3, 2⟩,
  ⟨-57450027243365838264, -57450027243365838263, 0, 4, 0⟩,
  ⟨-239529239753197681315, -239529239753197681314, 0, 4, 1⟩,
  ⟨422977768991735010467, 422977768991735010468, 0, 5, 0⟩,
  ⟨-21934419034026789407, -21934419034026789406, 1, 0, 0⟩,
  ⟨-101496612187439243151, -101496612187439243150, 1, 0, 1⟩,
  ⟨816012255525738450967, 816012255525738450968, 1, 0, 2⟩,
  ⟨-429568076685224613475, -429568076685224613474, 1, 0, 3⟩,
  ⟨-2401988542775435615517, -2401988542775435615516, 1, 0, 4⟩,
  ⟨21581274483447995140, 21581274483447995141, 1, 1, 0⟩,
  ⟨165639910561568895000, 165639910561568895001, 1, 1, 1⟩,
  ⟨-159448739673382752611, -159448739673382752610, 1, 1, 2⟩,
  ⟨-211599769649149801460, -211599769649149801459, 1, 1, 3⟩,
  ⟨270257901750066848599, 270257901750066848600, 1, 2, 0⟩,
  ⟨-89928341507629631292, -89928341507629631291, 1, 2, 1⟩,
  ⟨-4204032470850143293584, -4204032470850143293583, 1, 2, 2⟩,
  ⟨-17038241165434092541, -17038241165434092540, 1, 3, 0⟩,
  ⟨-1459140630310040870103, -1459140630310040870102, 1, 3, 1⟩,
  ⟨-494054900443643273410, -494054900443643273409, 1, 4, 0⟩,
  ⟨-4039601217678448787, -4039601217678448786, 2, 0, 0⟩,
  ⟨360854216569583117412, 360854216569583117413, 2, 0, 1⟩,
  ⟨-502762459386597425891, -502762459386597425890, 2, 0, 2⟩,
  ⟨394289684453773044102, 394289684453773044103, 2, 0, 3⟩,
  ⟨-515655164724754188836, -515655164724754188835, 2, 1, 0⟩,
  ⟨56987059170726507528, 56987059170726507529, 2, 1, 1⟩,
  ⟨7591088946966536013963, 7591088946966536013964, 2, 1, 2⟩,
  ⟨-25557361748151138812, -25557361748151138811, 2, 2, 0⟩,
  ⟨-2188710945465061305154, -2188710945465061305153, 2, 2, 1⟩,
  ⟨2615384853227006955099, 2615384853227006955100, 2, 3, 0⟩,
  ⟨100488422314225742184, 100488422314225742185, 3, 0, 0⟩,
  ⟨-55616997671271742751, -55616997671271742750, 3, 0, 1⟩,
  ⟨-1159900799141356849214, -1159900799141356849213, 3, 0, 2⟩,
  ⟨-229800108973463353055, -229800108973463353054, 3, 1, 0⟩,
  ⟨-958116959012790725260, -958116959012790725259, 3, 1, 1⟩,
  ⟨-988109800887286546819, -988109800887286546818, 3, 2, 0⟩,
  ⟨789763198063989561, 789763198063989562, 4, 0, 0⟩,
  ⟨-1698178607864570368278, -1698178607864570368277, 4, 0, 1⟩,
  ⟨2114888844958675052337, 2114888844958675052338, 4, 1, 0⟩,
  ⟨-5257433932824254247, -5257433932824254246, 5, 0, 0⟩]
def Z3ttv : List ZU := [
  ⟨390537693572634602, 390537693572634603, 0, 0, 0⟩,
  ⟨-3379168282186740990, -3379168282186740989, 0, 0, 1⟩,
  ⟨-12952812958780658072, -12952812958780658071, 0, 0, 2⟩,
  ⟨-31205641900349437481, -31205641900349437480, 0, 0, 3⟩,
  ⟨37654146369685383855, 37654146369685383856, 0, 0, 4⟩,
  ⟨196920402314112676014, 196920402314112676015, 0, 0, 5⟩,
  ⟨-21934419034026789407, -21934419034026789406, 0, 1, 0⟩,
  ⟨-101496612187439243151, -101496612187439243150, 0, 1, 1⟩,
  ⟨816012255525738450967, 816012255525738450968, 0, 1, 2⟩,
  ⟨-429568076685224613475, -429568076685224613474, 0, 1, 3⟩,
  ⟨-2401988542775435615517, -2401988542775435615516, 0, 1, 4⟩,
  ⟨-4039601217678448787, -4039601217678448786, 0, 2, 0⟩,
  ⟨360854216569583117412, 360854216569583117413, 0, 2, 1⟩,
  ⟨-502762459386597425891, -502762459386597425890, 0, 2, 2⟩,
  ⟨394289684453773044102, 394289684453773044103, 0, 2, 3⟩,
  ⟨100488422314225742184, 100488422314225742185, 0, 3, 0⟩,
  ⟨-55616997671271742751, -55616997671271742750, 0, 3, 1⟩,
  ⟨-1159900799141356849214, -1159900799141356849213, 0, 3, 2⟩,
  ⟨789763198063989561, 789763198063989562, 0, 4, 0⟩,
  ⟨-1698178607864570368278, -1698178607864570368277, 0, 4, 1⟩,
  ⟨-5257433932824254247, -5257433932824254246, 0, 5, 0⟩,
  ⟨42789458985487421734, 42789458985487421735, 1, 0, 0⟩,
  ⟨-4878102975767555715, -4878102975767555714, 1, 0, 1⟩,
  ⟨-433934556655252011734, -433934556655252011733, 1, 0, 2⟩,
  ⟨34757345656724366211, 34757345656724366212, 1, 0, 3⟩,
  ⟨1303051372374031578337, 1303051372374031578338, 1, 0, 4⟩,
  ⟨21581274483447995140, 21581274483447995141, 1, 1, 0⟩,
  ⟨165639910561568895000, 165639910561568895001, 1, 1, 1⟩,
  ⟨-159448739673382752611, -159448739673382752610, 1, 1, 2⟩,
  ⟨-211599769649149801460, -211599769649149801459, 1, 1, 3⟩,
  ⟨-515655164724754188836, -515655164724754188835, 1, 2, 0⟩,
  ⟨56987059170726507528, 56987059170726507529, 1, 2, 1⟩,
  ⟨7591088946966536013963, 7591088946966536013964, 1, 2, 2⟩,
  ⟨-229800108973463353055, -229800108973463353054, 1, 3, 0⟩,
  ⟨-958116959012790725260, -958116959012790725259, 1, 3, 1⟩,
  ⟨2114888844958675052337, 2114888844958675052338, 1, 4, 0⟩,
  ⟨10790637241723997570, 10790637241723997571, 2, 0, 0⟩,
  ⟨82819955280784447500, 82819955280784447501, 2, 0, 1⟩,
  ⟨-79724369836691376306, -79724369836691376305, 2, 0, 2⟩,
  ⟨-105799884824574900730, -105799884824574900729, 2, 0, 3⟩,
  ⟨270257901750066848599, 270257901750066848600, 2, 1, 0⟩,
  ⟨-89928341507629631292, -89928341507629631291, 2, 1, 1⟩,
  ⟨-4204032470850143293584, -4204032470850143293583, 2, 1, 2⟩,
  ⟨-25557361748151138812, -25557361748151138811, 2, 2, 0⟩,
  ⟨-2188710945465061305154, -2188710945465061305153, 2, 2, 1⟩,
  ⟨-988109800887286546819, -988109800887286546818, 2, 3, 0⟩,
  ⟨-171885054908251396279, -171885054908251396278, 3, 0, 0⟩,
  ⟨18995686390242169176, 18995686390242169177, 3, 0, 1⟩,
  ⟨2530362982322178671321, 2530362982322178671322, 3, 0, 2⟩,
  ⟨-17038241165434092541, -17038241165434092540, 3, 1, 0⟩,
  ⟨-1459140630310040870103, -1459140630310040870102, 3, 1, 1⟩,
  ⟨2615384853227006955099, 2615384853227006955100, 3, 2, 0⟩,
  ⟨-57450027243365838264, -57450027243365838263, 4, 0, 0⟩,
  ⟨-239529239753197681315, -239529239753197681314, 4, 0, 1⟩,
  ⟨-494054900443643273410, -494054900443643273409, 4, 1, 0⟩,
  ⟨422977768991735010467, 422977768991735010468, 5, 0, 0⟩]
def Z3ttt : List ZU := [
  ⟨-17443565554421288347, -17443565554421288346, 0, 0, 0⟩,
  ⟨-61468217421431120962, -61468217421431120961, 0, 0, 1⟩,
  ⟨-47991485226446967307, -47991485226446967306, 0, 0, 2⟩,
  ⟨659733542268033371366, 659733542268033371367, 0, 0, 3⟩,
  ⟨-378479904975488496859, -378479904975488496858, 0, 0, 4⟩,
  ⟨-1276400317650585796467, -1276400317650585796466, 0, 0, 5⟩,
  ⟨-3379168282186740990, -3379168282186740989, 0, 1, 0⟩,
  ⟨-25905625917561316143, -25905625917561316142, 0, 1, 1⟩,
  ⟨-93616925701048312441, -93616925701048312440, 0, 1, 2⟩,
  ⟨150616585478741535423, 150616585478741535424, 0, 1, 3⟩,
  ⟨984602011570563380070, 984602011570563380071, 0, 1, 4⟩,
  ⟨-50748306093719621576, -50748306093719621575, 0, 2, 0⟩,
  ⟨816012255525738450967, 816012255525738450968, 0, 2, 1⟩,
  ⟨-644352115027836920212, -644352115027836920211, 0, 2, 2⟩,
  ⟨-4803977085550871231034, -4803977085550871231033, 0, 2, 3⟩,
  ⟨120284738856527705804, 120284738856527705805, 0, 3, 0⟩,
  ⟨-335174972924398283927, -335174972924398283926, 0, 3, 1⟩,
  ⟨394289684453773044102, 394289684453773044103, 0, 3, 2⟩,
  ⟨-13904249417817935688, -13904249417817935687, 0, 4, 0⟩,
  ⟨-579950399570678424607, -579950399570678424606, 0, 4, 1⟩,
  ⟨-339635721572914073656, -339635721572914073655, 0, 5, 0⟩,
  ⟨-3379168282186740990, -3379168282186740989, 1, 0, 0⟩,
  ⟨-25905625917561316143, -25905625917561316142, 1, 0, 1⟩,
  ⟨-93616925701048312441, -93616925701048312440, 1, 0, 2⟩,
  ⟨150616585478741535423, 150616585478741535424, 1, 0, 3⟩,
  ⟨984602011570563380070, 984602011570563380071, 1, 0, 4⟩,
  ⟨-4878102975767555715, -4878102975767555714, 1, 1, 0⟩,
  ⟨-867869113310504023467, -867869113310504023466, 1, 1, 1⟩,
  ⟨104272036970173098633, 104272036970173098634, 1, 1, 2⟩,
  ⟨5212205489496126313348, 5212205489496126313349, 1, 1, 3⟩,
  ⟨82819955280784447500, 82819955280784447501, 1, 2, 0⟩,
  ⟨-159448739673382752611, -159448739673382752610, 1, 2, 1⟩,
  ⟨-317399654473724702190, -317399654473724702189, 1, 2, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 1, 3, 0⟩,
  ⟨5060725964644357342642, 5060725964644357342643, 1, 3, 1⟩,
  ⟨-239529239753197681315, -239529239753197681314, 1, 4, 0⟩,
  ⟨-50748306093719621576, -50748306093719621575, 2, 0, 0⟩,
  ⟨816012255525738450967, 816012255525738450968, 2, 0, 1⟩,
  ⟨-644352115027836920212, -644352115027836920211, 2, 0, 2⟩,
  ⟨-4803977085550871231034, -4803977085550871231033, 2, 0, 3⟩,
  ⟨82819955280784447500, 82819955280784447501, 2, 1, 0⟩,
  ⟨-159448739673382752611, -159448739673382752610, 2, 1, 1⟩,
  ⟨-317399654473724702190, -317399654473724702189, 2, 1, 2⟩,
  ⟨-44964170753814815646, -44964170753814815645, 2, 2, 0⟩,
  ⟨-4204032470850143293584, -4204032470850143293583, 2, 2, 1⟩,
  ⟨-729570315155020435052, -729570315155020435051, 2, 3, 0⟩,
  ⟨120284738856527705804, 120284738856527705805, 3, 0, 0⟩,
  ⟨-335174972924398283927, -335174972924398283926, 3, 0, 1⟩,
  ⟨394289684453773044102, 394289684453773044103, 3, 0, 2⟩,
  ⟨18995686390242169176, 18995686390242169177, 3, 1, 0⟩,
  ⟨5060725964644357342642, 5060725964644357342643, 3, 1, 1⟩,
  ⟨-729570315155020435052, -729570315155020435051, 3, 2, 0⟩,
  ⟨-13904249417817935688, -13904249417817935687, 4, 0, 0⟩,
  ⟨-579950399570678424607, -579950399570678424606, 4, 0, 1⟩,
  ⟨-239529239753197681315, -239529239753197681314, 4, 1, 0⟩,
  ⟨-339635721572914073656, -339635721572914073655, 5, 0, 0⟩]
def ZDG : List ZU := [
  ⟨18446744073709551616, 18446744073709551616, 0, 0, 0⟩,
  ⟨-18446744073709551616, -18446744073709551616, 2, 0, 0⟩,
  ⟨-18446744073709551616, -18446744073709551616, 0, 2, 0⟩,
  ⟨-18446744073709551616, -18446744073709551616, 0, 0, 2⟩,
  ⟨36893488147419103232, 36893488147419103232, 1, 1, 1⟩]
def ZNU : List ZU := [
  ⟨-18446744073709551616, -18446744073709551616, 0, 0, 1⟩,
  ⟨18446744073709551616, 18446744073709551616, 0, 0, 3⟩,
  ⟨55340232221128654848, 55340232221128654848, 1, 1, 0⟩,
  ⟨-55340232221128654848, -55340232221128654848, 1, 1, 2⟩,
  ⟨-36893488147419103232, -36893488147419103232, 1, 3, 0⟩,
  ⟨-18446744073709551616, -18446744073709551616, 2, 0, 1⟩,
  ⟨18446744073709551616, 18446744073709551616, 2, 0, 3⟩,
  ⟨110680464442257309696, 110680464442257309696, 2, 2, 1⟩,
  ⟨-55340232221128654848, -55340232221128654848, 3, 1, 0⟩,
  ⟨-55340232221128654848, -55340232221128654848, 3, 1, 2⟩,
  ⟨36893488147419103232, 36893488147419103232, 4, 0, 1⟩]
def ZNV : List ZU := [
  ⟨-18446744073709551616, -18446744073709551616, 0, 0, 1⟩,
  ⟨18446744073709551616, 18446744073709551616, 0, 0, 3⟩,
  ⟨55340232221128654848, 55340232221128654848, 1, 1, 0⟩,
  ⟨-55340232221128654848, -55340232221128654848, 1, 1, 2⟩,
  ⟨-36893488147419103232, -36893488147419103232, 3, 1, 0⟩,
  ⟨-18446744073709551616, -18446744073709551616, 0, 2, 1⟩,
  ⟨18446744073709551616, 18446744073709551616, 0, 2, 3⟩,
  ⟨110680464442257309696, 110680464442257309696, 2, 2, 1⟩,
  ⟨-55340232221128654848, -55340232221128654848, 1, 3, 0⟩,
  ⟨-55340232221128654848, -55340232221128654848, 1, 3, 2⟩,
  ⟨36893488147419103232, 36893488147419103232, 0, 4, 1⟩]

theorem hZ7 : Z7 = P7.map toZU := by decide +kernel
theorem hE7 : expOK P7 = true := by decide +kernel
theorem hZ2uu : Z2uu = Q2uu.map toZU := by decide +kernel
theorem hE2uu : expOK Q2uu = true := by decide +kernel
theorem hZ2vv : Z2vv = Q2vv.map toZU := by decide +kernel
theorem hE2vv : expOK Q2vv = true := by decide +kernel
theorem hZ2tt : Z2tt = Q2tt.map toZU := by decide +kernel
theorem hE2tt : expOK Q2tt = true := by decide +kernel
theorem hZ3uuu : Z3uuu = Q3uuu.map toZU := by decide +kernel
theorem hE3uuu : expOK Q3uuu = true := by decide +kernel
theorem hZ3uuv : Z3uuv = Q3uuv.map toZU := by decide +kernel
theorem hE3uuv : expOK Q3uuv = true := by decide +kernel
theorem hZ3uut : Z3uut = Q3uut.map toZU := by decide +kernel
theorem hE3uut : expOK Q3uut = true := by decide +kernel
theorem hZ3vvu : Z3vvu = Q3vvu.map toZU := by decide +kernel
theorem hE3vvu : expOK Q3vvu = true := by decide +kernel
theorem hZ3vvv : Z3vvv = Q3vvv.map toZU := by decide +kernel
theorem hE3vvv : expOK Q3vvv = true := by decide +kernel
theorem hZ3vvt : Z3vvt = Q3vvt.map toZU := by decide +kernel
theorem hE3vvt : expOK Q3vvt = true := by decide +kernel
theorem hZ3ttu : Z3ttu = Q3ttu.map toZU := by decide +kernel
theorem hE3ttu : expOK Q3ttu = true := by decide +kernel
theorem hZ3ttv : Z3ttv = Q3ttv.map toZU := by decide +kernel
theorem hE3ttv : expOK Q3ttv = true := by decide +kernel
theorem hZ3ttt : Z3ttt = Q3ttt.map toZU := by decide +kernel
theorem hE3ttt : expOK Q3ttt = true := by decide +kernel
theorem hZDG : ZDG = DGp.map toZU := by decide +kernel
theorem hEDG : expOK DGp = true := by decide +kernel
theorem hZNU : ZNU = NUp.map toZU := by decide +kernel
theorem hENU : expOK NUp = true := by decide +kernel
theorem hZNV : ZNV = NVp.map toZU := by decide +kernel
theorem hENV : expOK NVp = true := by decide +kernel

def swapU (m : UMono) : UMono := ⟨m.c, m.b, m.a, m.e⟩

theorem P7_perm : (P7.map swapU).Perm P7 := by decide +kernel

theorem DGp_eq (u v t : ℝ) : uev DGp u v t = Dg u v t := by
  simp only [uev, DGp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, UMono.ev]
  push_cast; unfold Dg; ring
theorem NUp_eq (u v t : ℝ) : uev NUp u v t = Nuu u v t := by
  simp only [uev, NUp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, UMono.ev]
  push_cast; unfold Nuu Dg; ring
theorem NVp_eq (u v t : ℝ) : uev NVp u v t = Nuu v u t := by
  simp only [uev, NVp, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, UMono.ev]
  push_cast; unfold Nuu Dg; ring

def gu7 : List ℚ := [(-1129 / 5000 : ℚ), (-809 / 4096 : ℚ), (-693 / 4096 : ℚ), (-461 / 4096 : ℚ), (-229 / 4096 : ℚ), (3 / 4096 : ℚ), (235 / 4096 : ℚ), (467 / 4096 : ℚ), (699 / 4096 : ℚ), (465 / 2048 : ℚ), (581 / 2048 : ℚ), (697 / 2048 : ℚ), (813 / 2048 : ℚ), (871 / 2048 : ℚ), (929 / 2048 : ℚ), (987 / 2048 : ℚ), (1045 / 2048 : ℚ), (537 / 1024 : ℚ), (1103 / 2048 : ℚ), (283 / 512 : ℚ), (283449 / 500000 : ℚ)]
def gt7 : List ℚ := [(-1129 / 5000 : ℚ), (-809 / 4096 : ℚ), (-693 / 4096 : ℚ), (-461 / 4096 : ℚ), (-229 / 4096 : ℚ), (3 / 4096 : ℚ), (235 / 4096 : ℚ), (467 / 4096 : ℚ), (699 / 4096 : ℚ), (465 / 2048 : ℚ), (581 / 2048 : ℚ), (697 / 2048 : ℚ), (813 / 2048 : ℚ), (929 / 2048 : ℚ), (987 / 2048 : ℚ), (1045 / 2048 : ℚ), (1103 / 2048 : ℚ), (283 / 512 : ℚ), (283449 / 500000 : ℚ)]
def nu7 : ℕ := 20
def nt7 : ℕ := 18
theorem gu7_0 : gu7.getD 0 0 = Lq := by decide +kernel
theorem gu7_n : gu7.getD nu7 0 = Mq := by decide +kernel
theorem gt7_0 : gt7.getD 0 0 = Lq := by decide +kernel
theorem gt7_n : gt7.getD nt7 0 = Mq := by decide +kernel

set_option maxRecDepth 10000 in
def gcRow0 : List (List (ℕ × ℕ)) :=
  [[(106, 17473), (105, 3283), (103, 7589), (99, 16864), (96, 8545), (93, 644), (89, 11240), (86, 3509), (82, 13829), (79, 5639), (75, 14745), (72, 4542), (68, 11317), (64, 16399), (62, 18168), (61, 1036), (59, 1530), (58, 1497), (57, 1258)],
  [(106, 8186), (104, 12533), (102, 17101), (99, 8618), (96, 750), (92, 11575), (89, 4270), (85, 15216), (82, 7589), (78, 18036), (75, 9164), (71, 17572), (68, 6346), (64, 11719), (62, 13631), (60, 14941), (58, 15575), (57, 15612), (56, 15442)],
  [(105, 17525), (104, 3866), (102, 8672), (99, 609), (95, 11433), (92, 4327), (88, 15661), (85, 8621), (82, 1290), (78, 12012), (75, 3400), (71, 12053), (68, 1058), (64, 6648), (62, 8664), (60, 10075), (58, 10805), (57, 10889), (56, 10765)],
  [(105, 760), (103, 5749), (101, 10928), (98, 3547), (94, 14980), (91, 8434), (88, 1972), (84, 13692), (81, 6777), (77, 17874), (74, 9602), (71, 256), (67, 7824), (63, 13636), (61, 15745), (59, 17236), (57, 18033), (56, 18144), (55, 18043)],
  [(104, 3463), (102, 8713), (100, 14135), (97, 7208), (94, 735), (90, 12817), (87, 6641), (84, 300), (80, 11883), (77, 4831), (73, 14967), (70, 5679), (66, 13252), (63, 704), (61, 2756), (59, 4169), (57, 4865), (56, 4915), (55, 4747)],
  [(103, 7171), (101, 12569), (99, 18121), (96, 11422), (93, 5126), (89, 17331), (86, 11232), (83, 4921), (79, 16487), (76, 9368), (73, 1081), (69, 9911), (65, 17230), (62, 4341), (60, 6185), (58, 7360), (56, 7782), (55, 7681), (54, 7350)],
  [(102, 11723), (100, 17153), (99, 4464), (95, 16045), (92, 9719), (89, 3540), (85, 15612), (82, 9122), (79, 2155), (75, 13050), (72, 4408), (68, 12807), (65, 1302), (61, 6080), (59, 7554), (57, 8319), (55, 8283), (54, 7934), (53, 7340)],
  [(101, 16979), (100, 4074), (98, 9572), (95, 2665), (91, 14381), (88, 7909), (85, 1338), (81, 12756), (78, 5335), (74, 15712), (71, 6471), (67, 14176), (64, 1862), (60, 5684), (58, 6613), (56, 6778), (54, 6080), (53, 5373), (52, 4400)],
  [(101, 4574), (99, 9748), (97, 15049), (94, 7726), (91, 676), (87, 11993), (84, 4859), (80, 15655), (77, 7545), (73, 17155), (70, 7049), (66, 13773), (63, 329), (59, 2835), (57, 3019), (55, 2367), (53, 768), (51, 17875), (50, 16388)],
  [(100, 10982), (98, 15851), (97, 2558), (93, 12866), (90, 5125), (86, 15699), (83, 7766), (79, 17696), (76, 8641), (72, 17215), (69, 5951), (65, 11371), (61, 14741), (57, 15519), (55, 14723), (53, 12998), (51, 10215), (50, 8380), (49, 6215)],
  [(99, 17737), (98, 3901), (96, 8446), (92, 17846), (89, 9150), (86, 416), (82, 9714), (79, 194), (75, 8197), (71, 15416), (68, 2646), (64, 6375), (60, 7815), (56, 6346), (54, 4276), (52, 1148), (49, 15112), (48, 12432), (47, 9371)],
  [(99, 6551), (97, 10411), (95, 14368), (92, 4273), (88, 12628), (85, 2590), (81, 10508), (77, 17819), (74, 5932), (70, 11424), (66, 15036), (62, 16608), (58, 15579), (54, 11220), (52, 7497), (50, 2543), (47, 14465), (46, 10670), (45, 6419)],
  [(98, 13883), (96, 16994), (95, 1909), (91, 8568), (87, 15336), (84, 3643), (80, 9817), (76, 15269), (73, 1378), (69, 4689), (65, 5871), (61, 4700), (57, 509), (52, 10713), (50, 4830), (47, 15765), (45, 6662), (44, 1363), (42, 13796)],
  [(98, 8479), (96, 11141), (94, 13895), (91, 1341), (87, 7165), (83, 12792), (79, 17933), (76, 3982), (72, 7203), (68, 9218), (64, 8951), (60, 6135), (56, 34), (51, 7954), (49, 737), (46, 10170), (43, 17652), (42, 11394), (41, 4489)],
  [(98, 3103), (96, 5261), (94, 7508), (90, 12223), (86, 16991), (83, 3216), (79, 7199), (75, 10314), (71, 12200), (67, 12755), (63, 10852), (59, 6170), (54, 16188), (50, 3173), (47, 12706), (45, 2074), (42, 7520), (41, 116), (39, 10261)],
  [(97, 16033), (95, 17626), (94, 1014), (90, 4576), (86, 8159), (82, 11453), (78, 14137), (74, 15865), (70, 16248), (66, 15157), (62, 11398), (58, 4589), (53, 12100), (48, 14326), (46, 3732), (43, 9307), (40, 12303), (39, 3503), (37, 12109)],
  [(97, 10693), (95, 11650), (93, 12688), (89, 14960), (85, 17213), (82, 822), (78, 2047), (74, 2214), (70, 901), (65, 16246), (61, 10375), (57, 1127), (52, 5735), (47, 4366), (44, 9899), (41, 12946), (38, 12937), (37, 2399), (35, 9067)],
  [(97, 8020), (95, 8633), (93, 9322), (89, 10885), (85, 12412), (81, 13567), (77, 13994), (73, 13306), (69, 11064), (65, 7081), (61, 43), (56, 7740), (51, 10719), (46, 7308), (43, 11591), (40, 13167), (37, 11383), (35, 18106), (34, 5298)],
  [(97, 5349), (95, 5590), (93, 5909), (89, 6722), (85, 7479), (81, 7832), (77, 7412), (73, 5816), (69, 2582), (64, 15803), (60, 7515), (55, 13750), (50, 14963), (45, 9317), (42, 12217), (39, 12152), (36, 8363), (34, 13896), (32, 18033)],
  [(97, 2671), (95, 2520), (93, 2446), (89, 2464), (85, 2404), (81, 1904), (77, 583), (72, 16320), (68, 12028), (64, 5775), (59, 14443), (55, 800), (50, 93), (44, 10291), (41, 11653), (38, 9743), (35, 3668), (33, 7825), (31, 10376)],
  [(96, 18272), (94, 17713), (92, 17225), (88, 16401), (84, 15472), (80, 14066), (76, 11786), (72, 8189), (68, 2766), (63, 13556), (59, 2476), (54, 5425), (49, 2621), (43, 10102), (40, 9743), (37, 5741), (33, 15331), (31, 17876), (30, 239)]]

set_option maxRecDepth 10000 in
def gcRow1 : List (List (ℕ × ℕ)) :=
  [[(106, 8186), (104, 12533), (102, 17101), (99, 8618), (96, 750), (92, 11575), (89, 4270), (85, 15216), (82, 7589), (78, 18036), (75, 9164), (71, 17572), (68, 6346), (64, 11719), (62, 13631), (60, 14941), (58, 15575), (57, 15612), (56, 15442)],
  [(105, 18169), (104, 4537), (102, 9366), (99, 1352), (95, 12225), (92, 5172), (88, 16561), (85, 9579), (82, 2310), (78, 13098), (75, 4559), (71, 13292), (68, 2385), (64, 8075), (62, 10146), (60, 11615), (58, 12409), (57, 12527), (56, 12438)],
  [(105, 10283), (103, 15131), (102, 1914), (98, 12604), (95, 5573), (91, 17174), (88, 10596), (85, 3929), (81, 15258), (78, 8027), (74, 18059), (71, 8751), (67, 16397), (64, 4030), (62, 6220), (60, 7808), (58, 8719), (57, 8895), (56, 8864)],
  [(104, 13734), (103, 682), (101, 6094), (97, 17427), (94, 10993), (91, 4838), (87, 17060), (84, 10852), (81, 4304), (77, 15765), (74, 7859), (70, 17186), (67, 6837), (63, 13047), (61, 15363), (59, 17069), (57, 18088), (57, 13), (56, 30)],
  [(104, 59), (102, 5536), (100, 11172), (97, 4649), (93, 16867), (90, 11042), (87, 5246), (83, 17584), (80, 11244), (77, 4575), (73, 15104), (70, 6224), (66, 14226), (63, 2136), (61, 4431), (59, 6099), (57, 7062), (56, 7252), (55, 7228)],
  [(103, 5634), (101, 11236), (99, 16993), (96, 10684), (93, 4773), (89, 17359), (86, 11642), (83, 5717), (79, 17677), (76, 10963), (73, 3100), (69, 12379), (66, 1877), (62, 7813), (60, 9939), (58, 11412), (56, 12152), (55, 12219), (54, 12062)],
  [(102, 12035), (100, 17658), (99, 5159), (95, 17118), (92, 11170), (89, 5371), (85, 17830), (82, 11739), (79, 5185), (75, 16512), (72, 8331), (68, 17225), (65, 6261), (61, 11637), (59, 13439), (57, 14552), (55, 14893), (54, 14742), (53, 14356)],
  [(102, 871), (100, 6421), (98, 12098), (95, 5562), (91, 17648), (88, 11562), (85, 5388), (81, 17220), (78, 10238), (75, 2778), (71, 12342), (68, 2297), (64, 8893), (60, 13402), (58, 14711), (56, 15285), (54, 15032), (53, 14561), (52, 13836)],
  [(101, 8612), (99, 13959), (98, 1151), (94, 12473), (91, 5800), (87, 17506), (84, 10783), (81, 3714), (77, 14374), (74, 6188), (70, 14938), (67, 3976), (63, 9527), (59, 12825), (57, 13452), (55, 13282), (53, 12211), (52, 11300), (51, 10112)],
  [(100, 16920), (99, 3686), (97, 8846), (94, 1216), (90, 12148), (87, 4822), (83, 15619), (80, 7713), (76, 17465), (73, 8292), (69, 15947), (66, 3761), (62, 7925), (58, 9624), (56, 9351), (54, 8199), (52, 6049), (51, 4556), (50, 2754)],
  [(100, 7398), (98, 11997), (96, 16709), (93, 8174), (89, 18160), (86, 9843), (83, 1295), (79, 10577), (76, 832), (72, 8666), (68, 14892), (65, 1114), (61, 3474), (57, 3092), (55, 1645), (52, 17509), (50, 13943), (49, 11685), (48, 9073)],
  [(99, 16563), (98, 2298), (96, 6425), (92, 14976), (89, 5431), (85, 14133), (82, 4240), (78, 12096), (75, 823), (71, 7006), (67, 11412), (63, 13903), (59, 13957), (55, 10900), (53, 7936), (51, 3831), (48, 16714), (47, 13449), (46, 9768)],
  [(99, 7834), (97, 11094), (95, 14463), (92, 3194), (88, 10377), (84, 17455), (81, 5861), (77, 11918), (73, 17018), (70, 2818), (66, 4920), (62, 4833), (58, 1941), (53, 13739), (51, 8801), (49, 2510), (46, 12943), (45, 8334), (44, 3216)],
  [(99, 3596), (97, 6410), (95, 9325), (91, 15442), (88, 3393), (84, 9509), (80, 15210), (77, 1900), (73, 5857), (69, 8722), (65, 9454), (61, 7824), (57, 3159), (52, 12861), (50, 6713), (47, 17370), (45, 7973), (44, 2518), (42, 14789)],
  [(98, 17717), (97, 1746), (95, 4158), (91, 9251), (87, 14460), (84, 1197), (80, 5771), (76, 9568), (72, 12244), (68, 13719), (64, 12905), (60, 9529), (56, 2845), (51, 10142), (49, 2593), (46, 11674), (44, 478), (42, 12321), (41, 5206)],
  [(98, 13645), (96, 15388), (94, 17236), (91, 2892), (87, 6933), (83, 10764), (79, 14075), (75, 16533), (71, 17769), (67, 17678), (63, 15116), (59, 9756), (55, 760), (50, 5277), (47, 14394), (45, 3318), (42, 8282), (41, 619), (39, 10490)],
  [(98, 9651), (96, 10758), (94, 11965), (90, 14634), (86, 17365), (83, 1542), (79, 3435), (75, 4387), (71, 4001), (67, 2140), (62, 15895), (58, 8267), (53, 14909), (48, 16183), (46, 5068), (43, 10079), (40, 12455), (39, 3317), (37, 11562)],
  [(98, 7680), (96, 8439), (94, 9303), (90, 11268), (86, 13285), (82, 15024), (78, 16143), (74, 16272), (70, 14997), (66, 12165), (62, 6523), (57, 15940), (53, 2793), (48, 2237), (45, 8322), (42, 12057), (39, 12924), (38, 2917), (36, 10195)],
  [(98, 5732), (96, 6122), (94, 6613), (90, 7836), (86, 9095), (82, 10051), (78, 10348), (74, 9603), (70, 7382), (66, 3512), (61, 15001), (57, 4765), (52, 8312), (47, 5762), (44, 10637), (41, 12961), (38, 12141), (37, 1154), (35, 7334)],
  [(98, 3799), (96, 3799), (94, 3898), (90, 4333), (86, 4788), (82, 4912), (78, 4335), (74, 2660), (69, 17731), (65, 12753), (61, 4685), (56, 11297), (51, 13101), (46, 8371), (43, 11910), (40, 12663), (37, 9944), (35, 16142), (34, 2760)],
  [(98, 1887), (96, 1470), (94, 1154), (90, 751), (86, 352), (81, 17891), (77, 16386), (73, 13718), (69, 9412), (65, 3248), (60, 12132), (55, 17172), (50, 17083), (45, 9957), (42, 12015), (39, 11005), (36, 6130), (34, 11045), (32, 14499)]]

set_option maxRecDepth 10000 in
def gcRow2 : List (List (ℕ × ℕ)) :=
  [[],
  [(105, 10283), (103, 15131), (102, 1914), (98, 12604), (95, 5573), (91, 17174), (88, 10596), (85, 3929), (81, 15258), (78, 8027), (74, 18059), (71, 8751), (67, 16397), (64, 4030), (62, 6220), (60, 7808), (58, 8719), (57, 8895), (56, 8864)],
  [(105, 3367), (103, 8442), (101, 13708), (98, 6523), (94, 18147), (91, 11809), (88, 5561), (84, 17509), (81, 10838), (78, 3895), (74, 14210), (71, 5177), (67, 13095), (64, 998), (62, 3324), (60, 5048), (58, 6097), (57, 6342), (56, 6380)],
  [(104, 8740), (102, 14161), (101, 1489), (97, 13205), (94, 7121), (91, 1301), (87, 13848), (84, 7955), (81, 1717), (77, 13483), (74, 5882), (70, 15517), (67, 5481), (63, 12016), (61, 14501), (59, 16379), (57, 17577), (56, 17894), (55, 18005)],
  [(103, 15197), (102, 2584), (100, 8407), (97, 2233), (93, 14794), (90, 9295), (87, 3823), (83, 16482), (80, 10463), (77, 4117), (73, 14977), (70, 6441), (66, 14802), (63, 3093), (61, 5591), (59, 7469), (57, 8654), (56, 8960), (55, 9055)],
  [(103, 4331), (101, 10108), (99, 16032), (96, 10057), (93, 4474), (89, 17386), (86, 11994), (83, 6398), (80, 392), (76, 12324), (73, 4823), (69, 14483), (66, 4390), (62, 10771), (60, 13136), (58, 14862), (56, 15871), (55, 16079), (54, 16069)],
  [(102, 12543), (101, 55), (99, 5995), (95, 18275), (92, 12648), (89, 7172), (86, 1660), (82, 14210), (79, 8010), (76, 1406), (72, 11922), (69, 2941), (65, 10741), (61, 16632), (60, 414), (58, 1828), (56, 2491), (55, 2512), (54, 2303)],
  [(102, 3207), (100, 8906), (98, 14736), (95, 8513), (92, 2618), (88, 15155), (85, 9320), (82, 3206), (78, 14901), (75, 7842), (71, 17841), (68, 8272), (64, 15397), (61, 2201), (59, 3839), (57, 4769), (55, 4900), (54, 4635), (53, 4125)],
  [(101, 12786), (99, 18276), (98, 5627), (94, 17245), (91, 10890), (88, 4627), (84, 16556), (81, 9862), (78, 2624), (74, 13177), (71, 4109), (67, 11984), (63, 18139), (60, 3828), (58, 4843), (56, 5093), (54, 4482), (53, 3819), (52, 2890)],
  [(101, 4716), (99, 9891), (97, 15187), (94, 7860), (91, 807), (87, 12122), (84, 4986), (80, 15780), (77, 7669), (73, 17278), (70, 7172), (66, 13895), (63, 453), (59, 2961), (57, 3145), (55, 2495), (53, 898), (51, 18005), (50, 16520)],
  [(100, 15419), (99, 1870), (97, 6722), (93, 16764), (90, 8773), (87, 810), (83, 10952), (80, 2364), (76, 11400), (73, 1469), (69, 8305), (65, 13524), (61, 16693), (57, 17265), (55, 16365), (53, 14534), (51, 11642), (50, 9751), (49, 7529)],
  [(100, 8375), (98, 12511), (96, 16765), (93, 7324), (89, 16405), (86, 7179), (82, 16004), (79, 6030), (75, 13591), (72, 2078), (68, 7180), (64, 10479), (60, 11485), (56, 9572), (54, 7272), (52, 3910), (49, 17630), (48, 14825), (47, 11637)],
  [(100, 1826), (98, 5208), (96, 8706), (92, 16021), (89, 5250), (85, 12725), (82, 1587), (78, 8166), (74, 13866), (71, 357), (67, 3268), (63, 4134), (59, 2384), (54, 15577), (52, 11464), (50, 6106), (47, 17606), (46, 13591), (45, 9114)],
  [(99, 17023), (98, 1672), (96, 4719), (92, 11130), (88, 17734), (85, 5961), (81, 12140), (77, 17685), (74, 3982), (70, 7591), (66, 9199), (62, 8612), (58, 5206), (53, 16467), (51, 11247), (49, 4662), (46, 14786), (45, 10016), (44, 4730)],
  [(99, 14076), (97, 16498), (96, 753), (92, 6147), (88, 11719), (84, 17188), (81, 3965), (77, 8352), (73, 11716), (69, 13995), (65, 14137), (61, 11908), (57, 6623), (52, 15671), (50, 9177), (48, 1170), (45, 9688), (44, 4030), (42, 16090)],
  [(99, 11270), (97, 13123), (95, 15095), (92, 1056), (88, 5474), (84, 9756), (80, 13602), (76, 16690), (73, 368), (69, 1152), (64, 17940), (60, 13849), (56, 6420), (51, 12923), (49, 4950), (46, 13581), (44, 1904), (42, 13491), (41, 6107)],
  [(99, 8606), (97, 9820), (95, 11155), (91, 14136), (87, 17258), (84, 1910), (80, 4374), (76, 6005), (72, 6424), (68, 5522), (64, 2133), (59, 14223), (55, 4333), (50, 7885), (47, 16480), (45, 4845), (42, 9204), (41, 1216), (39, 10742)],
  [(99, 7330), (97, 8196), (95, 9186), (91, 11467), (87, 13884), (83, 16113), (79, 17822), (76, 356), (71, 18224), (67, 16396), (63, 11975), (59, 4592), (54, 11633), (49, 13527), (47, 2839), (44, 8384), (41, 11436), (40, 2706), (38, 11417)],
  [(99, 6098), (97, 6595), (95, 7213), (91, 8755), (87, 10423), (83, 11884), (79, 12793), (75, 12782), (71, 11442), (67, 8628), (63, 3105), (58, 12765), (54, 30), (49, 126), (46, 6666), (43, 10977), (40, 12581), (39, 3022), (37, 10817)],
  [(99, 4906), (97, 5010), (95, 5236), (91, 5995), (87, 6869), (83, 7514), (79, 7573), (75, 6664), (71, 4357), (67, 491), (62, 12089), (58, 2098), (53, 6069), (48, 4208), (45, 9571), (42, 12518), (39, 12508), (38, 2018), (36, 8777)],
  [(99, 3758), (97, 3444), (95, 3255), (91, 3182), (87, 3213), (83, 2991), (79, 2146), (75, 279), (70, 15243), (66, 10252), (62, 2284), (57, 9139), (52, 11383), (47, 7382), (44, 11447), (41, 12880), (38, 11056), (36, 17813), (35, 5086)]]

set_option maxRecDepth 10000 in
def gcRow3 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [(104, 8740), (102, 14161), (101, 1489), (97, 13205), (94, 7121), (91, 1301), (87, 13848), (84, 7955), (81, 1717), (77, 13483), (74, 5882), (70, 15517), (67, 5481), (63, 12016), (61, 14501), (59, 16379), (57, 17577), (56, 17894), (55, 18005)],
  [(103, 17834), (102, 5318), (100, 11223), (97, 5231), (93, 17973), (90, 12672), (87, 7405), (84, 1980), (80, 14496), (77, 8401), (74, 1235), (70, 11302), (67, 1699), (63, 8672), (61, 11379), (59, 13484), (57, 14912), (56, 15348), (55, 15578)],
  [(103, 9675), (101, 15614), (100, 3439), (96, 16087), (93, 10878), (90, 5873), (87, 887), (83, 14025), (80, 8483), (77, 2614), (73, 13961), (70, 5924), (66, 14806), (63, 3646), (61, 6432), (59, 8611), (57, 10110), (56, 10579), (55, 10841)],
  [(103, 2375), (101, 8417), (99, 14599), (96, 9124), (93, 4036), (89, 17438), (86, 12535), (83, 7434), (80, 1934), (76, 14384), (73, 7426), (69, 17660), (66, 8180), (62, 15228), (60, 17951), (59, 1755), (57, 3166), (56, 3586), (55, 3794)],
  [(102, 14145), (101, 1901), (99, 8075), (96, 2546), (92, 15683), (89, 10698), (86, 5684), (83, 449), (79, 13089), (76, 7051), (72, 18172), (69, 9846), (66, 62), (62, 6748), (60, 9266), (58, 11145), (56, 12307), (55, 12592), (54, 12658)],
  [(102, 8388), (100, 14298), (99, 2073), (95, 14584), (92, 9164), (89, 3889), (85, 16866), (82, 11295), (79, 5268), (75, 17131), (72, 9507), (69, 684), (65, 8641), (61, 14687), (59, 16847), (58, 37), (56, 778), (55, 838), (54, 668)],
  [(102, 3318), (100, 9014), (98, 14840), (95, 8611), (92, 2710), (88, 15242), (85, 9402), (82, 3283), (78, 14973), (75, 7910), (71, 17904), (68, 8331), (64, 15452), (61, 2251), (59, 3888), (57, 4815), (55, 4944), (54, 4677), (53, 4166)],
  [(101, 17218), (100, 4308), (98, 9801), (95, 2884), (91, 14592), (88, 8111), (85, 1533), (81, 12944), (78, 5517), (74, 15888), (71, 6642), (67, 14343), (64, 2024), (60, 5843), (58, 6771), (56, 6934), (54, 6236), (53, 5528), (52, 4554)],
  [(101, 13522), (100, 136), (98, 5169), (94, 15612), (91, 8087), (88, 648), (84, 11382), (81, 3462), (77, 13254), (74, 4177), (70, 11992), (67, 40), (63, 4525), (59, 6657), (57, 6651), (55, 5807), (53, 4014), (52, 2721), (51, 1134)],
  [(101, 10537), (99, 14819), (98, 962), (94, 10199), (91, 1453), (87, 11077), (84, 2239), (80, 11299), (77, 1402), (73, 9158), (69, 15387), (66, 1704), (62, 4269), (58, 4229), (56, 3017), (54, 867), (51, 15950), (50, 13893), (49, 11502)],
  [(101, 8319), (99, 11830), (97, 15482), (94, 4898), (90, 12908), (87, 2666), (83, 10523), (79, 17917), (76, 6271), (72, 12176), (68, 16401), (65, 525), (61, 646), (56, 16127), (54, 13361), (52, 9519), (50, 4444), (49, 1385), (47, 16237)],
  [(101, 7526), (99, 10576), (97, 13774), (94, 2276), (90, 9373), (86, 16508), (83, 5115), (79, 11525), (75, 17145), (72, 3652), (68, 6688), (64, 7806), (60, 6466), (56, 1972), (53, 16565), (51, 11693), (49, 5479), (48, 1802), (46, 16000)],
  [(101, 6967), (99, 9504), (97, 12185), (93, 17961), (90, 5745), (86, 11845), (82, 17693), (79, 4700), (75, 9162), (71, 12741), (67, 14441), (63, 14088), (59, 11094), (55, 4695), (52, 18211), (50, 12155), (48, 4626), (47, 233), (45, 13668)],
  [(101, 6662), (99, 8620), (97, 10731), (93, 15366), (90, 2004), (86, 6948), (82, 11609), (78, 15685), (75, 549), (71, 2748), (67, 2944), (63, 928), (58, 14358), (54, 5784), (51, 18061), (49, 10636), (47, 1576), (45, 14645), (44, 8882)],
  [(101, 6639), (99, 7947), (97, 9413), (93, 12771), (89, 16432), (86, 1780), (82, 5112), (78, 7806), (74, 9514), (70, 10160), (66, 8658), (62, 4758), (57, 16048), (53, 4973), (50, 15816), (48, 6795), (45, 14237), (44, 8012), (43, 1181)],
  [(101, 6743), (99, 7696), (97, 8812), (93, 11473), (89, 14438), (85, 17382), (82, 1689), (78, 3630), (74, 4542), (70, 4338), (66, 1905), (61, 15268), (57, 7073), (52, 12905), (50, 4642), (47, 13022), (45, 1141), (43, 12650), (42, 5205)],
  [(101, 6930), (99, 7508), (97, 8251), (93, 10178), (89, 12401), (85, 14598), (81, 16438), (77, 17579), (73, 17646), (69, 16539), (65, 13113), (61, 7067), (56, 15901), (52, 1930), (49, 11096), (47, 195), (44, 5496), (42, 16380), (41, 8258)],
  [(101, 7207), (99, 7385), (97, 7733), (93, 8877), (89, 10318), (85, 11721), (81, 12747), (77, 13039), (73, 12208), (69, 10138), (65, 5653), (60, 16720), (56, 5888), (51, 8594), (48, 16811), (46, 4839), (43, 8910), (42, 803), (40, 10230)],
  [(101, 7578), (99, 7332), (97, 7265), (93, 7573), (89, 8183), (85, 8745), (81, 8905), (77, 8294), (73, 6506), (69, 3409), (64, 16092), (60, 7585), (55, 13582), (50, 14526), (48, 3408), (45, 8562), (42, 11274), (41, 2399), (39, 10987)]]

set_option maxRecDepth 10000 in
def gcRow4 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [(103, 9675), (101, 15614), (100, 3439), (96, 16087), (93, 10878), (90, 5873), (87, 887), (83, 14025), (80, 8483), (77, 2614), (73, 13961), (70, 5924), (66, 14806), (63, 3646), (61, 6432), (59, 8611), (57, 10110), (56, 10579), (55, 10841)],
  [(103, 5049), (101, 11165), (99, 17433), (96, 12134), (93, 7225), (90, 2514), (86, 16112), (83, 11223), (80, 5950), (77, 345), (73, 11956), (70, 4185), (66, 13336), (63, 2455), (61, 5384), (59, 7710), (57, 9361), (56, 9908), (55, 10249)],
  [(103, 1247), (101, 7442), (99, 13778), (96, 8595), (93, 3797), (89, 17485), (86, 12870), (83, 8060), (80, 2855), (76, 15610), (73, 8970), (70, 1239), (66, 10420), (62, 17857), (61, 2488), (59, 4814), (57, 6460), (56, 7002), (55, 7338)],
  [(102, 16503), (101, 4398), (99, 10700), (96, 5443), (93, 557), (89, 14153), (86, 9434), (83, 4507), (79, 17474), (76, 11784), (73, 4981), (69, 15366), (66, 6036), (62, 13230), (60, 16026), (58, 18204), (57, 1388), (56, 1844), (55, 2089)],
  [(102, 14255), (101, 2008), (99, 8179), (96, 2644), (92, 15775), (89, 10785), (86, 5766), (83, 526), (79, 13162), (76, 7119), (72, 18237), (69, 9907), (66, 118), (62, 6801), (60, 9316), (58, 11193), (56, 12353), (55, 12637), (54, 12703)],
  [(102, 12766), (101, 271), (99, 6204), (96, 183), (92, 12833), (89, 7347), (86, 1825), (82, 14365), (79, 8156), (76, 1543), (72, 12050), (69, 3061), (65, 10853), (61, 16736), (60, 514), (58, 1924), (56, 2582), (55, 2601), (54, 2390)],
  [(102, 12062), (100, 17483), (99, 4786), (95, 16351), (92, 10011), (89, 3818), (85, 15877), (82, 9376), (79, 2398), (75, 13282), (72, 4631), (68, 13021), (65, 1507), (61, 6277), (59, 7747), (57, 8508), (55, 8469), (54, 8118), (53, 7522)],
  [(102, 12183), (100, 17119), (99, 3941), (95, 14558), (92, 7268), (89, 124), (85, 11217), (82, 3725), (78, 14021), (75, 5532), (71, 14040), (68, 2902), (64, 8352), (60, 11637), (58, 12296), (56, 12189), (54, 11216), (53, 10369), (52, 9256)],
  [(102, 13219), (100, 17527), (99, 3725), (95, 13110), (92, 4597), (88, 14527), (85, 6076), (81, 15612), (78, 6287), (74, 14723), (71, 3462), (67, 9047), (63, 12770), (59, 14136), (57, 13742), (55, 12505), (53, 10312), (52, 8815), (51, 7023)],
  [(102, 15294), (101, 532), (99, 4214), (95, 12043), (92, 1980), (88, 10362), (85, 343), (81, 8272), (77, 15584), (74, 3979), (70, 9163), (66, 12745), (62, 14271), (58, 13178), (56, 11429), (54, 8733), (52, 4954), (51, 2611), (49, 18231)],
  [(102, 16778), (101, 1545), (99, 4758), (95, 11663), (92, 686), (88, 8154), (84, 15510), (81, 4189), (77, 10516), (73, 16183), (70, 1965), (66, 4354), (62, 4569), (58, 2001), (55, 17735), (53, 14154), (51, 9410), (50, 6549), (49, 3322)],
  [(103, 331), (101, 2838), (99, 5526), (95, 11397), (91, 17697), (88, 5845), (84, 12166), (80, 18085), (77, 5010), (73, 9524), (69, 12371), (65, 13421), (61, 12155), (57, 7914), (55, 4416), (52, 18125), (50, 12275), (49, 8817), (48, 4960)],
  [(103, 2532), (101, 4441), (99, 6541), (95, 11257), (91, 16418), (88, 3420), (84, 8584), (80, 13316), (76, 17310), (73, 2230), (69, 3689), (65, 3229), (61, 288), (56, 12446), (54, 7885), (52, 2133), (49, 13306), (48, 9157), (47, 4569)],
  [(103, 5153), (101, 6389), (99, 7830), (95, 11254), (91, 15137), (88, 861), (84, 4730), (80, 8134), (76, 10745), (72, 12515), (68, 12410), (64, 10244), (60, 5402), (55, 15388), (53, 9604), (51, 2512), (48, 12202), (47, 7246), (46, 1799)],
  [(103, 6634), (101, 7509), (99, 8590), (95, 11309), (91, 14496), (87, 17826), (84, 2688), (80, 5368), (76, 7226), (72, 8202), (68, 7242), (64, 4140), (59, 16551), (55, 7031), (53, 567), (50, 11027), (48, 1582), (46, 14471), (45, 8538)],
  [(103, 8243), (101, 8734), (99, 9435), (95, 11406), (91, 13855), (87, 16447), (84, 563), (80, 2475), (76, 3533), (72, 3667), (68, 1796), (63, 15996), (59, 8986), (54, 16475), (52, 9276), (50, 626), (47, 8576), (46, 2667), (44, 14504)],
  [(103, 9992), (101, 10068), (99, 10364), (95, 11546), (91, 13213), (87, 15023), (83, 16647), (79, 17745), (75, 17954), (71, 17192), (67, 14352), (63, 9184), (59, 973), (54, 7072), (51, 17382), (49, 7853), (46, 14816), (45, 8365), (44, 1318)],
  [(103, 11881), (101, 11523), (99, 11393), (95, 11732), (91, 12569), (87, 13549), (83, 14332), (79, 14565), (75, 13870), (71, 12154), (67, 8279), (63, 1971), (58, 10773), (53, 15372), (51, 6522), (48, 14338), (46, 1922), (44, 13176), (43, 5488)]]

set_option maxRecDepth 10000 in
def gcRow5 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [(103, 1247), (101, 7442), (99, 13778), (96, 8595), (93, 3797), (89, 17485), (86, 12870), (83, 8060), (80, 2855), (76, 15610), (73, 8970), (70, 1239), (66, 10420), (62, 17857), (61, 2488), (59, 4814), (57, 6460), (56, 7002), (55, 7338)],
  [(103, 911), (101, 7156), (99, 13541), (96, 8453), (93, 3748), (89, 17530), (86, 13008), (83, 8292), (80, 3184), (76, 16038), (73, 9502), (70, 1880), (66, 11178), (63, 441), (61, 3442), (59, 5839), (57, 7562), (56, 8144), (55, 8521)],
  [(103, 1356), (101, 7549), (99, 13882), (96, 8693), (93, 3889), (89, 17572), (86, 12952), (83, 8137), (80, 2928), (76, 15679), (73, 9035), (70, 1300), (66, 10477), (62, 17910), (61, 2540), (59, 4864), (57, 6507), (56, 7049), (55, 7383)],
  [(103, 2596), (101, 8632), (99, 14807), (96, 9321), (93, 4221), (89, 17613), (86, 12700), (83, 7590), (80, 2081), (76, 14523), (73, 7556), (69, 17782), (66, 8295), (62, 15334), (60, 18054), (59, 1854), (57, 3261), (56, 3678), (55, 3885)],
  [(103, 4667), (101, 10433), (99, 16347), (96, 10355), (93, 4755), (89, 17651), (86, 12244), (83, 6634), (80, 614), (76, 12533), (73, 5019), (69, 14667), (66, 4561), (62, 10930), (60, 13289), (58, 15009), (56, 16012), (55, 16217), (54, 16204)],
  [(103, 7613), (101, 12995), (100, 262), (96, 11818), (93, 5502), (89, 17688), (86, 11571), (83, 5244), (79, 16794), (76, 9661), (73, 1359), (69, 10176), (65, 17481), (62, 4580), (60, 6418), (58, 7586), (56, 8002), (55, 7899), (54, 7565)],
  [(103, 11557), (101, 16427), (100, 3199), (96, 13767), (93, 6491), (89, 17724), (86, 10653), (83, 3363), (79, 13929), (76, 5785), (72, 14724), (69, 4117), (65, 10217), (61, 14303), (59, 15431), (57, 15848), (55, 15462), (54, 14936), (53, 14164)],
  [(103, 16625), (102, 2572), (100, 6968), (96, 16268), (93, 7754), (89, 17759), (86, 9460), (83, 929), (79, 10226), (76, 776), (72, 8344), (68, 14583), (65, 817), (61, 3187), (59, 3387), (57, 2816), (55, 1373), (54, 289), (52, 17237)],
  [(104, 4765), (102, 8143), (100, 11714), (97, 1129), (93, 9338), (89, 17793), (86, 7945), (82, 16148), (79, 5541), (75, 12740), (72, 266), (68, 4655), (64, 7189), (60, 7359), (58, 6360), (56, 4511), (54, 1695), (52, 18184), (51, 16071)],
  [(104, 8545), (102, 11427), (100, 14516), (97, 2987), (93, 10270), (89, 17810), (86, 7047), (82, 14324), (79, 2769), (75, 8990), (71, 13784), (67, 17072), (64, 111), (59, 17262), (57, 15541), (55, 12919), (53, 9269), (52, 7013), (51, 4436)],
  [(104, 12767), (102, 15094), (100, 17642), (97, 5061), (93, 11309), (89, 17827), (86, 6041), (82, 12283), (78, 17970), (75, 4793), (71, 8430), (67, 10480), (63, 10475), (59, 7830), (57, 5291), (55, 1789), (52, 15487), (51, 12723), (50, 9614)],
  [(104, 17486), (103, 929), (101, 2867), (97, 7377), (93, 12464), (89, 17843), (86, 4915), (82, 10001), (78, 14501), (75, 97), (71, 2434), (67, 3092), (63, 1567), (58, 15531), (56, 12059), (54, 7552), (52, 1857), (50, 16809), (49, 13085)],
  [(105, 4522), (103, 5531), (101, 6782), (97, 9963), (93, 13759), (89, 17860), (86, 3654), (82, 7444), (78, 10616), (74, 13136), (70, 14012), (66, 13099), (62, 9856), (58, 3592), (55, 17355), (53, 11695), (51, 4741), (50, 715), (48, 14579)],
  [(105, 7406), (103, 8033), (101, 8912), (97, 11372), (93, 14464), (89, 17868), (86, 2966), (82, 6052), (78, 8499), (74, 10267), (70, 10345), (66, 8572), (62, 4384), (57, 15358), (55, 10229), (53, 3928), (50, 14573), (49, 10168), (48, 5330)],
  [(105, 10459), (103, 10682), (101, 11172), (97, 12861), (93, 15209), (89, 17877), (86, 2238), (82, 4576), (78, 6255), (74, 7226), (70, 6454), (66, 3766), (61, 16871), (57, 8406), (55, 2643), (52, 13953), (50, 5538), (49, 723), (47, 13752)],
  [(105, 13696), (103, 13491), (101, 13562), (97, 14440), (93, 15999), (89, 17885), (86, 1464), (82, 3010), (78, 3874), (74, 3998), (70, 2323), (65, 16961), (61, 10687), (57, 1002), (54, 12858), (52, 5123), (49, 14188), (48, 8928), (47, 3183)],
  [(105, 17134), (103, 16476), (101, 16100), (97, 16116), (93, 16837), (89, 17894), (86, 643), (82, 1347), (78, 1344), (74, 567), (69, 16232), (65, 11527), (61, 4100), (56, 11406), (54, 4226), (51, 13987), (49, 3860), (47, 16416), (46, 10156)]]

set_option maxRecDepth 10000 in
def gcRow6 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [(103, 1356), (101, 7549), (99, 13882), (96, 8693), (93, 3889), (89, 17572), (86, 12952), (83, 8137), (80, 2928), (76, 15679), (73, 9035), (70, 1300), (66, 10477), (62, 17910), (61, 2540), (59, 4864), (57, 6507), (56, 7049), (55, 7383)],
  [(103, 5270), (101, 11379), (99, 17637), (96, 12330), (93, 7410), (90, 2689), (86, 16277), (83, 11379), (80, 6097), (77, 484), (73, 12087), (70, 4308), (66, 13451), (63, 2562), (61, 5488), (59, 7810), (57, 9457), (56, 10001), (55, 10341)],
  [(103, 10009), (101, 15934), (100, 3754), (96, 16384), (93, 11158), (90, 6138), (87, 1137), (83, 14261), (80, 8706), (77, 2824), (73, 14159), (70, 6110), (66, 14979), (63, 3808), (61, 6588), (59, 8761), (57, 10254), (56, 10720), (55, 10979)],
  [(103, 15649), (102, 3023), (100, 8833), (97, 2634), (93, 15173), (90, 9652), (87, 4160), (83, 16800), (80, 10763), (77, 4399), (73, 15242), (70, 6689), (66, 15034), (63, 3310), (61, 5799), (59, 7670), (57, 8847), (56, 9149), (55, 9239)],
  [(104, 4012), (102, 9246), (100, 14653), (97, 7694), (94, 1199), (90, 13256), (87, 7057), (84, 694), (80, 12257), (77, 5186), (73, 15302), (70, 5997), (66, 13552), (63, 987), (61, 3031), (59, 4436), (57, 5123), (56, 5170), (55, 4997)],
  [(104, 11823), (102, 16507), (101, 3119), (97, 13413), (94, 5931), (90, 17022), (87, 9872), (84, 2564), (80, 13175), (77, 5141), (73, 14264), (70, 3925), (66, 10389), (62, 14957), (60, 16378), (58, 17130), (56, 17128), (55, 16814), (54, 16269)],
  [(105, 2724), (103, 6717), (101, 10914), (98, 1604), (94, 11138), (91, 2689), (87, 12614), (84, 4083), (80, 13462), (77, 4178), (73, 12007), (70, 314), (66, 5346), (62, 8369), (60, 8965), (58, 8847), (56, 7922), (55, 7125), (54, 6079)],
  [(105, 13523), (103, 16628), (102, 1695), (98, 9009), (94, 16936), (91, 6922), (87, 15299), (84, 5223), (80, 13041), (77, 2170), (73, 8350), (69, 13231), (65, 16422), (61, 17452), (59, 16977), (57, 15727), (55, 13597), (54, 12166), (53, 10463)],
  [(106, 1378), (104, 3967), (102, 6793), (98, 13118), (95, 1811), (91, 9165), (87, 16627), (84, 5637), (80, 12531), (77, 720), (73, 5920), (69, 9771), (65, 11862), (61, 11695), (59, 10575), (57, 8640), (55, 5779), (54, 3962), (53, 1857)],
  [(106, 8067), (104, 10065), (102, 12321), (98, 17549), (95, 5189), (91, 11508), (87, 17948), (84, 5936), (80, 11798), (76, 17233), (73, 3034), (69, 5727), (65, 6578), (61, 5059), (59, 3206), (57, 493), (54, 15099), (53, 12841), (52, 10277)],
  [(106, 15376), (104, 16720), (103, 70), (99, 4070), (95, 8801), (91, 13966), (88, 963), (84, 6110), (80, 10816), (76, 15071), (72, 17940), (69, 1030), (65, 484), (60, 15734), (58, 13050), (56, 9450), (54, 4803), (53, 2039), (51, 17249)],
  [(107, 5159), (105, 5763), (103, 6665), (99, 9282), (95, 12688), (91, 16559), (88, 2277), (84, 6147), (80, 9557), (76, 12489), (72, 13973), (68, 13899), (64, 11773), (60, 6985), (58, 3354), (55, 17042), (53, 11302), (52, 7957), (51, 4257)],
  [(107, 9483), (105, 9683), (103, 10193), (99, 12057), (95, 14743), (91, 17909), (88, 2935), (84, 6108), (80, 8814), (76, 11023), (72, 11751), (68, 10875), (64, 7883), (60, 2138), (57, 16285), (55, 11111), (53, 4765), (52, 1096), (50, 15357)],
  [(107, 14022), (105, 13797), (103, 13895), (99, 14963), (95, 16881), (92, 1007), (88, 3593), (84, 6029), (80, 7986), (76, 9430), (72, 9355), (68, 7626), (64, 3711), (59, 15246), (57, 10532), (55, 4756), (52, 16058), (51, 12040), (50, 7635)],
  [(108, 546), (105, 18121), (103, 17776), (99, 18002), (96, 825), (92, 2448), (88, 4252), (84, 5906), (80, 7070), (76, 7701), (72, 6772), (68, 4135), (63, 17537), (59, 9678), (57, 4363), (54, 16242), (52, 8540), (51, 4146), (49, 17645)],
  [(108, 5600), (106, 4431), (104, 3611), (100, 2923), (96, 3158), (92, 3938), (88, 4913), (84, 5736), (80, 6057), (76, 5824), (72, 3987), (68, 382), (63, 12732), (59, 3703), (56, 16045), (54, 8926), (52, 465), (50, 13964), (49, 8733)]]

set_option maxRecDepth 10000 in
def gcRow7 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [(103, 10009), (101, 15934), (100, 3754), (96, 16384), (93, 11158), (90, 6138), (87, 1137), (83, 14261), (80, 8706), (77, 2824), (73, 14159), (70, 6110), (66, 14979), (63, 3808), (61, 6588), (59, 8761), (57, 10254), (56, 10720), (55, 10979)],
  [(104, 20), (102, 5756), (100, 11648), (97, 5631), (94, 58), (90, 13029), (87, 7742), (84, 2298), (80, 14796), (77, 8684), (74, 1501), (70, 11552), (67, 1933), (63, 8890), (61, 11589), (59, 13686), (57, 15107), (56, 15539), (55, 15764)],
  [(104, 9314), (102, 14718), (101, 2029), (97, 13710), (94, 7601), (91, 1754), (87, 14275), (84, 8358), (81, 2097), (77, 13841), (74, 6219), (70, 15833), (67, 5777), (63, 12292), (61, 14766), (59, 16634), (57, 17822), (56, 18135), (55, 18241)],
  [(105, 1423), (103, 6392), (101, 11548), (98, 4136), (94, 15536), (91, 8960), (88, 2469), (84, 14162), (81, 7221), (77, 18295), (74, 9998), (71, 630), (67, 8176), (63, 13967), (61, 16065), (59, 17545), (58, 31), (57, 136), (56, 31)],
  [(105, 13192), (103, 17567), (102, 3896), (98, 13678), (95, 5768), (91, 16497), (88, 9047), (85, 1500), (81, 11932), (78, 3780), (74, 12847), (71, 2521), (67, 9076), (63, 13824), (61, 15377), (59, 16291), (57, 16486), (56, 16285), (55, 15865)],
  [(106, 8299), (104, 11930), (102, 15796), (99, 5925), (95, 14975), (92, 6138), (88, 15752), (85, 6989), (81, 16212), (78, 6851), (74, 14685), (71, 3090), (67, 8324), (63, 11673), (61, 12488), (59, 12632), (57, 12018), (56, 11398), (55, 10544)],
  [(107, 5363), (105, 8053), (103, 11008), (99, 17653), (96, 6768), (92, 14615), (89, 4368), (85, 12364), (82, 1750), (78, 9150), (74, 15406), (71, 2180), (67, 5704), (63, 7232), (61, 7081), (59, 6212), (57, 4532), (56, 3354), (55, 1926)],
  [(107, 13901), (105, 16032), (104, 181), (100, 5804), (96, 12207), (93, 812), (89, 7937), (85, 15021), (82, 3497), (78, 9981), (74, 15297), (71, 1098), (67, 3597), (63, 4028), (61, 3292), (59, 1810), (56, 17782), (55, 16264), (54, 14484)],
  [(108, 4879), (106, 6383), (104, 8190), (100, 12651), (96, 17953), (93, 5510), (89, 11600), (85, 17663), (82, 5120), (78, 10579), (74, 14841), (70, 17846), (67, 889), (63, 79), (60, 16982), (58, 14802), (56, 11732), (55, 9826), (54, 7644)],
  [(108, 14881), (106, 15683), (104, 16814), (101, 1712), (97, 5786), (93, 10441), (89, 15375), (86, 1996), (82, 6613), (78, 10923), (74, 14000), (70, 15774), (66, 15814), (62, 13601), (60, 11450), (58, 8476), (56, 4562), (55, 2212), (53, 17870)],
  [(109, 7533), (107, 7541), (105, 7907), (101, 9617), (97, 12309), (93, 15639), (90, 982), (86, 4625), (82, 7965), (78, 10985), (74, 12733), (70, 13120), (66, 11689), (62, 7885), (60, 4879), (58, 999), (55, 14421), (54, 11562), (53, 8389)],
  [(109, 13356), (107, 12933), (105, 12885), (101, 13803), (97, 15745), (94, 59), (90, 2993), (86, 5940), (82, 8584), (78, 10901), (74, 11923), (70, 11551), (66, 9315), (62, 4636), (60, 1159), (57, 15080), (55, 9666), (54, 6524), (53, 3058)],
  [(110, 1203), (108, 314), (105, 18079), (101, 18156), (98, 1025), (94, 2860), (90, 5047), (86, 7257), (82, 9162), (78, 10734), (74, 10985), (70, 9807), (66, 6712), (62, 1101), (59, 15421), (57, 10506), (55, 4519), (54, 1074), (52, 15591)],
  [(110, 7617), (108, 6240), (106, 5269), (102, 4444), (98, 4734), (94, 5754), (90, 7147), (86, 8575), (82, 9697), (78, 10478), (74, 9910), (70, 7875), (66, 3866), (61, 15559), (59, 11040), (57, 5551), (54, 17249), (53, 13477), (52, 9353)],
  [(110, 14339), (108, 12444), (106, 10977), (102, 9198), (98, 8589), (94, 8748), (90, 9300), (86, 9896), (82, 10187), (78, 10126), (74, 8688), (70, 5740), (66, 755), (61, 11384), (59, 6287), (57, 182), (54, 11218), (53, 7093), (52, 2601)]]

set_option maxRecDepth 10000 in
def gcRow8 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [(104, 9314), (102, 14718), (101, 2029), (97, 13710), (94, 7601), (91, 1754), (87, 14275), (84, 8358), (81, 2097), (77, 13841), (74, 6219), (70, 15833), (67, 5777), (63, 12292), (61, 14766), (59, 16634), (57, 17822), (56, 18135), (55, 18241)],
  [(105, 4070), (103, 9123), (101, 14369), (98, 7145), (95, 445), (91, 12362), (88, 6083), (84, 18001), (81, 11302), (78, 4332), (74, 14620), (71, 5563), (67, 13456), (64, 1335), (62, 3649), (60, 5360), (58, 6397), (57, 6636), (56, 6668)],
  [(106, 49), (104, 4627), (102, 9410), (99, 1304), (95, 12088), (92, 4945), (88, 16244), (85, 9172), (82, 1809), (78, 12502), (75, 3861), (71, 12486), (68, 1464), (64, 7029), (62, 9031), (60, 10429), (58, 11146), (57, 11224), (56, 11093)],
  [(106, 15902), (105, 1580), (103, 5757), (99, 14779), (96, 6200), (92, 16328), (89, 8354), (86, 340), (82, 10363), (79, 1859), (75, 10629), (72, 61), (68, 6437), (64, 11074), (62, 12600), (60, 13509), (58, 13724), (57, 13544), (56, 13151)],
  [(107, 15376), (106, 241), (104, 3643), (100, 11193), (97, 1221), (93, 10036), (90, 795), (86, 9859), (83, 382), (79, 8999), (75, 16584), (72, 4818), (68, 9967), (64, 13330), (62, 14195), (60, 14421), (58, 13927), (57, 13381), (56, 12614)],
  [(108, 17165), (107, 1019), (105, 3440), (101, 9130), (97, 15698), (94, 4562), (90, 12023), (87, 1230), (83, 8526), (79, 15631), (76, 3388), (72, 8370), (68, 11917), (64, 13602), (62, 13588), (60, 12903), (58, 11459), (57, 10420), (56, 9148)],
  [(109, 9999), (107, 11501), (105, 13339), (101, 17928), (98, 5192), (94, 11357), (90, 17876), (87, 6161), (83, 12550), (80, 454), (76, 5601), (72, 9651), (68, 12233), (64, 12903), (62, 12355), (60, 11115), (58, 9088), (57, 7747), (56, 6163)],
  [(110, 3651), (108, 4476), (106, 5657), (102, 9015), (98, 13391), (95, 170), (91, 5625), (87, 11180), (83, 16551), (80, 3445), (76, 7567), (72, 10570), (68, 12062), (64, 11581), (62, 10426), (60, 8553), (58, 5861), (57, 4174), (56, 2234)],
  [(110, 16488), (108, 16553), (106, 17004), (103, 720), (99, 3802), (95, 7637), (91, 11906), (87, 16306), (84, 2237), (80, 6299), (76, 9270), (72, 11092), (68, 11355), (64, 9570), (62, 7727), (60, 5132), (58, 1683), (56, 17901), (55, 15552)],
  [(111, 12181), (109, 11381), (107, 11007), (103, 11429), (99, 13054), (95, 15511), (92, 157), (88, 3262), (84, 6217), (80, 9008), (76, 10685), (72, 11177), (68, 10052), (64, 6791), (62, 4165), (60, 749), (57, 14734), (56, 12199), (55, 9381)],
  [(112, 1356), (110, 73), (107, 17499), (103, 17076), (99, 17912), (96, 1334), (92, 3549), (88, 5948), (84, 8207), (80, 10304), (76, 11276), (72, 11041), (68, 9154), (64, 5082), (62, 2025), (59, 16458), (57, 11663), (56, 8876), (55, 5800)],
  [(112, 9130), (110, 7348), (108, 6038), (104, 4699), (100, 4682), (96, 5581), (92, 7027), (88, 8678), (84, 10198), (80, 11560), (76, 11782), (72, 10775), (68, 8079), (64, 3142), (61, 17926), (59, 13574), (57, 8266), (56, 5210), (55, 1854)],
  [(112, 17249), (110, 14934), (108, 13120), (104, 10824), (100, 9912), (96, 9964), (92, 10599), (88, 11456), (84, 12192), (80, 12773), (76, 12199), (72, 10370), (68, 6813), (64, 954), (61, 15246), (59, 10375), (57, 4517), (56, 1172), (54, 15818)],
  [(113, 7554), (111, 4652), (109, 2276), (104, 17202), (100, 15345), (96, 14502), (92, 14270), (88, 14287), (84, 14191), (80, 13942), (76, 12521), (72, 9818), (68, 5342), (63, 16799), (61, 12263), (59, 6837), (57, 389), (55, 15035), (54, 11057)]]

set_option maxRecDepth 10000 in
def gcRow9 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(106, 49), (104, 4627), (102, 9410), (99, 1304), (95, 12088), (92, 4945), (88, 16244), (85, 9172), (82, 1809), (78, 12502), (75, 3861), (71, 12486), (68, 1464), (64, 7029), (62, 9031), (60, 10429), (58, 11146), (57, 11224), (56, 11093)],
  [(107, 57), (105, 4102), (103, 8378), (99, 17605), (96, 9246), (93, 1305), (89, 11862), (86, 4095), (82, 14381), (79, 6158), (75, 15232), (72, 4999), (68, 11744), (64, 16797), (63, 250), (61, 1405), (59, 1884), (58, 1845), (57, 1598)],
  [(108, 1922), (106, 5267), (104, 8883), (100, 16867), (97, 7364), (93, 16646), (90, 7900), (86, 17481), (83, 8554), (79, 17758), (76, 7679), (72, 14912), (69, 2532), (65, 6763), (63, 8106), (61, 8845), (59, 8904), (58, 8652), (57, 8192)],
  [(109, 5974), (107, 8433), (105, 11198), (101, 17599), (98, 6629), (94, 14529), (91, 4483), (87, 12818), (84, 2690), (80, 10730), (76, 17803), (73, 5595), (69, 10371), (65, 13438), (63, 14187), (61, 14320), (59, 13759), (58, 13191), (57, 12409)],
  [(110, 12749), (108, 14092), (106, 15792), (103, 1932), (99, 7373), (95, 13533), (92, 1833), (88, 8581), (84, 15216), (81, 3455), (77, 9037), (73, 13635), (69, 16897), (66, 106), (64, 51), (61, 17660), (59, 16249), (58, 15243), (57, 14015)],
  [(111, 8268), (109, 8945), (107, 10014), (103, 13226), (99, 17566), (96, 4420), (92, 10032), (88, 15837), (85, 3255), (81, 8899), (77, 13587), (73, 17286), (70, 1329), (66, 1890), (64, 1343), (62, 145), (59, 16508), (58, 15231), (57, 13726)],
  [(112, 4770), (110, 4700), (108, 5052), (104, 6937), (100, 10042), (96, 14015), (93, 234), (89, 4983), (85, 9675), (81, 14312), (77, 17993), (74, 2375), (70, 3681), (66, 3163), (64, 2055), (62, 276), (59, 16037), (58, 14449), (57, 12624)],
  [(113, 2405), (111, 1483), (109, 1033), (105, 1416), (101, 3139), (97, 5813), (93, 9093), (89, 12657), (85, 16196), (82, 1401), (78, 3949), (74, 5488), (70, 5620), (66, 3878), (64, 2131), (61, 17992), (59, 14762), (58, 12817), (57, 10626)],
  [(114, 1348), (111, 17711), (109, 16362), (105, 15065), (101, 15236), (97, 16455), (94, 65), (90, 2300), (86, 4545), (82, 6781), (78, 8055), (74, 8303), (70, 7108), (66, 3978), (64, 1505), (61, 16611), (59, 12594), (58, 10240), (57, 7628)],
  [(114, 10505), (112, 8105), (110, 6251), (106, 4013), (102, 3321), (98, 3739), (94, 4880), (90, 6389), (86, 7927), (82, 9470), (78, 10048), (74, 9590), (70, 7667), (66, 3775), (64, 902), (61, 15593), (59, 11139), (58, 8559), (57, 5715)],
  [(115, 1823), (112, 17090), (110, 14714), (106, 11500), (102, 9908), (98, 9483), (94, 9825), (90, 10564), (86, 11354), (82, 12161), (78, 12000), (74, 10791), (70, 8094), (66, 3389), (64, 89), (61, 14335), (59, 9416), (58, 6593), (57, 3499)],
  [(115, 11835), (113, 8271), (111, 5311), (107, 1024), (102, 16729), (98, 15411), (94, 14906), (90, 14836), (86, 14830), (82, 14855), (78, 13908), (74, 11902), (70, 8381), (66, 2809), (63, 17354), (61, 12824), (59, 7405), (58, 4322), (57, 960)],
  [(116, 4099), (113, 18105), (111, 14549), (107, 9156), (103, 5567), (99, 3278), (95, 1858), (91, 911), (87, 59), (82, 17555), (78, 15773), (74, 12917), (70, 8518), (66, 2020), (63, 16078), (61, 11038), (59, 5084), (58, 1722), (56, 16373)]]

set_option maxRecDepth 10000 in
def gcRow10 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(108, 1922), (106, 5267), (104, 8883), (100, 16867), (97, 7364), (93, 16646), (90, 7900), (86, 17481), (83, 8554), (79, 17758), (76, 7679), (72, 14912), (69, 2532), (65, 6763), (63, 8106), (61, 8845), (59, 8904), (58, 8652), (57, 8192)],
  [(109, 8339), (107, 10908), (105, 13788), (102, 2155), (98, 9691), (94, 17836), (91, 8049), (87, 16652), (84, 6808), (80, 15150), (77, 4250), (73, 10700), (69, 15872), (66, 1082), (64, 2073), (62, 2468), (60, 2189), (59, 1770), (58, 1144)],
  [(110, 17272), (109, 615), (107, 2569), (103, 7477), (99, 13426), (96, 1828), (92, 8967), (88, 16288), (85, 5226), (81, 12408), (78, 384), (74, 5741), (70, 9839), (66, 12287), (64, 12747), (62, 12608), (60, 11791), (59, 11101), (58, 10203)],
  [(112, 11199), (110, 11544), (108, 12316), (104, 15036), (101, 713), (97, 5550), (93, 10955), (89, 16634), (86, 4006), (82, 9683), (78, 14487), (75, 93), (71, 2748), (67, 3741), (65, 3464), (63, 2577), (61, 997), (59, 18221), (58, 16929)],
  [(113, 9643), (111, 9242), (109, 9314), (105, 10730), (101, 13490), (97, 17226), (94, 3314), (90, 8017), (86, 12754), (82, 17528), (79, 3144), (75, 6173), (71, 7948), (67, 8047), (65, 7313), (63, 5959), (61, 3902), (60, 2581), (59, 1041)],
  [(114, 9260), (112, 8020), (110, 7298), (106, 7249), (102, 8672), (98, 11172), (94, 14391), (90, 18000), (87, 3384), (83, 7142), (79, 10058), (75, 12092), (71, 12867), (67, 11945), (65, 10688), (63, 8799), (61, 6191), (60, 4587), (59, 2759)],
  [(115, 10231), (113, 8043), (111, 6424), (107, 4718), (103, 4639), (99, 5748), (95, 7664), (91, 10037), (87, 12539), (83, 15154), (79, 16941), (75, 17852), (71, 17493), (67, 15409), (65, 13553), (63, 11051), (61, 7811), (60, 5882), (59, 3723)],
  [(116, 12779), (114, 9506), (112, 6867), (108, 3287), (104, 1506), (100, 1050), (96, 1503), (92, 2490), (88, 3662), (84, 4991), (80, 5506), (76, 5147), (72, 3504), (68, 100), (65, 15864), (63, 12661), (61, 8696), (60, 6394), (59, 3854)],
  [(117, 5613), (115, 1728), (112, 16762), (108, 12168), (104, 9470), (100, 8160), (96, 7816), (92, 8046), (88, 8492), (84, 9118), (80, 8937), (76, 7884), (72, 5536), (68, 1406), (65, 16794), (63, 13204), (61, 8838), (60, 6330), (59, 3578)],
  [(117, 17159), (115, 12654), (113, 8854), (109, 3143), (104, 17699), (100, 15489), (96, 14303), (92, 13736), (88, 13411), (84, 13289), (80, 12369), (76, 10577), (72, 7479), (68, 2575), (65, 17563), (63, 13559), (61, 8764), (60, 6033), (59, 3055)],
  [(118, 11056), (116, 5843), (114, 1382), (109, 12749), (105, 7994), (101, 4803), (97, 2700), (93, 1270), (89, 125), (84, 17511), (80, 15805), (76, 13227), (72, 9330), (68, 3600), (65, 18159), (63, 13713), (61, 8458), (60, 5490), (59, 2268)],
  [(119, 5539), (116, 17789), (114, 12662), (110, 4515), (105, 16873), (101, 12661), (97, 9602), (93, 7266), (89, 5248), (85, 3489), (81, 946), (76, 15832), (72, 11084), (68, 4472), (66, 271), (63, 13653), (61, 7905), (60, 4683), (59, 1199)]]

set_option maxRecDepth 10000 in
def gcRow11 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(110, 17272), (109, 615), (107, 2569), (103, 7477), (99, 13426), (96, 1828), (92, 8967), (88, 16288), (85, 5226), (81, 12408), (78, 384), (74, 5741), (70, 9839), (66, 12287), (64, 12747), (62, 12608), (60, 11791), (59, 11101), (58, 10203)],
  [(112, 13312), (110, 13793), (108, 14701), (104, 17689), (101, 3653), (97, 8767), (93, 14461), (90, 2146), (86, 8136), (82, 14149), (79, 1015), (75, 5315), (71, 8404), (67, 9880), (65, 9868), (63, 9264), (61, 7990), (60, 7074), (59, 5951)],
  [(114, 13127), (112, 12199), (110, 11782), (106, 12340), (102, 14375), (98, 17491), (95, 3059), (91, 7320), (87, 11693), (83, 16176), (80, 1571), (76, 4450), (72, 6153), (68, 6266), (66, 5575), (64, 4292), (62, 2336), (61, 1078), (59, 17912)],
  [(115, 14790), (113, 13019), (111, 11809), (107, 10915), (103, 11645), (99, 13569), (95, 16317), (92, 1262), (88, 4665), (84, 8228), (80, 11033), (76, 13045), (72, 13894), (68, 13157), (66, 12039), (64, 10326), (62, 7935), (61, 6456), (60, 4767)],
  [(116, 17850), (114, 15125), (112, 13019), (108, 10486), (104, 9745), (100, 10327), (96, 11841), (92, 13922), (88, 16232), (85, 455), (81, 2251), (77, 3277), (73, 3153), (69, 1441), (66, 18131), (64, 15920), (62, 13022), (61, 11286), (60, 9336)],
  [(118, 4348), (116, 495), (113, 15598), (109, 11209), (105, 8805), (101, 7877), (97, 7992), (93, 8772), (89, 9851), (85, 11201), (81, 11857), (77, 11767), (73, 10535), (69, 7708), (67, 5532), (65, 2747), (62, 17565), (61, 15531), (60, 13278)],
  [(119, 10963), (117, 5862), (115, 1542), (110, 13271), (106, 8983), (102, 6344), (98, 4889), (94, 4197), (90, 3888), (86, 3916), (82, 3284), (78, 1930), (73, 17740), (69, 13642), (67, 10820), (65, 7376), (63, 3220), (62, 842), (60, 16541)],
  [(120, 5983), (118, 158), (115, 13438), (111, 5752), (107, 407), (102, 15101), (98, 12795), (94, 11303), (90, 10239), (86, 9543), (82, 8206), (78, 6158), (74, 2975), (69, 16478), (67, 13299), (65, 9491), (63, 4961), (62, 2392), (60, 17897)],
  [(121, 1602), (118, 13264), (116, 7612), (111, 16889), (107, 10462), (103, 5888), (99, 2651), (95, 300), (90, 16726), (86, 15260), (82, 13172), (78, 10386), (74, 6467), (70, 921), (67, 15661), (65, 11464), (63, 6533), (62, 3760), (61, 755)],
  [(121, 16113), (119, 8750), (117, 2327), (112, 10267), (108, 2632), (103, 15252), (99, 11048), (95, 7794), (91, 5060), (87, 2775), (82, 18189), (78, 14617), (74, 9912), (70, 3569), (67, 17901), (65, 13286), (63, 7927), (62, 4933), (61, 1705)],
  [(122, 13168), (120, 4903), (117, 15885), (113, 4139), (108, 13481), (104, 6702), (100, 1441), (95, 15501), (91, 11858), (87, 8701), (83, 4964), (79, 554), (74, 13313), (70, 6117), (68, 1711), (65, 14950), (63, 9131), (62, 5902), (61, 2432)]]

set_option maxRecDepth 10000 in
def gcRow12 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(114, 13127), (112, 12199), (110, 11782), (106, 12340), (102, 14375), (98, 17491), (95, 3059), (91, 7320), (87, 11693), (83, 16176), (80, 1571), (76, 4450), (72, 6153), (68, 6266), (66, 5575), (64, 4292), (62, 2336), (61, 1078), (59, 17912)],
  [(117, 1310), (114, 16972), (112, 15037), (108, 12846), (104, 12439), (100, 13361), (96, 15213), (92, 17652), (89, 2032), (85, 4940), (81, 7149), (77, 8620), (73, 8982), (69, 7809), (67, 6493), (65, 4596), (63, 2036), (62, 478), (60, 17015)],
  [(118, 6641), (116, 3074), (114, 201), (109, 14592), (105, 12726), (101, 12337), (97, 12998), (93, 14334), (89, 15994), (85, 17949), (82, 949), (78, 1554), (74, 1080), (69, 17395), (67, 15678), (65, 13383), (63, 10425), (62, 8669), (61, 6706)],
  [(119, 13648), (117, 8962), (115, 5052), (110, 17541), (106, 14022), (102, 12154), (98, 11467), (94, 11562), (90, 12070), (86, 12944), (82, 13215), (78, 12831), (74, 11397), (70, 8470), (68, 6287), (66, 3525), (64, 99), (62, 16409), (61, 14210)],
  [(121, 4433), (118, 16639), (116, 11549), (112, 3656), (107, 16487), (103, 12945), (99, 10737), (95, 9432), (91, 8636), (87, 8289), (83, 7391), (79, 5881), (75, 3352), (70, 17644), (68, 14921), (66, 11618), (64, 7646), (63, 5380), (62, 2904)],
  [(122, 15757), (120, 8265), (118, 1752), (113, 9639), (109, 2071), (104, 14870), (100, 10943), (96, 8058), (92, 5785), (88, 4056), (84, 1834), (79, 17346), (75, 13567), (71, 8320), (69, 4976), (67, 1048), (64, 14746), (63, 12160), (62, 9361)],
  [(123, 13344), (121, 4983), (118, 15917), (114, 4204), (109, 13697), (105, 7193), (101, 2304), (96, 16830), (92, 13761), (88, 11274), (84, 8325), (80, 4834), (76, 366), (71, 12736), (69, 9048), (67, 4773), (64, 18119), (63, 15355), (62, 12376)],
  [(124, 11692), (122, 2395), (119, 12500), (114, 17514), (110, 7513), (105, 18123), (101, 12244), (97, 7566), (93, 3624), (89, 329), (84, 14907), (80, 10667), (76, 5464), (71, 17103), (69, 13047), (67, 8400), (65, 3068), (64, 112), (62, 15239)],
  [(125, 10879), (123, 562), (120, 9765), (115, 13181), (111, 1788), (106, 11205), (102, 4230), (97, 16836), (93, 11988), (89, 7837), (85, 3289), (80, 16551), (76, 10565), (72, 3120), (69, 16972), (67, 11926), (65, 6188), (64, 3026), (62, 17945)],
  [(126, 11004), (123, 17776), (121, 7785), (116, 9472), (111, 14837), (107, 4711), (102, 14841), (98, 8121), (94, 2285), (89, 15513), (85, 10085), (81, 4194), (76, 15671), (72, 7391), (70, 2519), (67, 15347), (65, 9173), (64, 5790), (63, 2184)]]

set_option maxRecDepth 10000 in
def gcRow13 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(118, 6641), (116, 3074), (114, 201), (109, 14592), (105, 12726), (101, 12337), (97, 12998), (93, 14334), (89, 15994), (85, 17949), (82, 949), (78, 1554), (74, 1080), (69, 17395), (67, 15678), (65, 13383), (63, 10425), (62, 8669), (61, 6706)],
  [(119, 13980), (117, 9349), (115, 5488), (110, 18069), (106, 14648), (102, 12870), (98, 12280), (94, 12472), (90, 13079), (86, 14058), (82, 14439), (78, 14173), (74, 12869), (70, 10085), (68, 7979), (66, 5299), (64, 1962), (63, 18), (61, 16169)],
  [(121, 4996), (118, 17313), (116, 12326), (112, 4645), (107, 17677), (103, 14334), (99, 12330), (95, 11229), (91, 10643), (87, 10514), (83, 9847), (79, 8585), (75, 6324), (71, 2612), (69, 51), (66, 15220), (64, 11433), (63, 9264), (62, 6888)],
  [(122, 16413), (120, 9106), (118, 2774), (113, 10994), (109, 3761), (104, 16873), (100, 13270), (96, 10710), (92, 8773), (88, 7389), (84, 5532), (80, 3133), (75, 18077), (71, 13296), (69, 10205), (67, 6546), (65, 2231), (63, 18098), (62, 15457)],
  [(124, 12264), (122, 3243), (119, 13608), (115, 893), (110, 9598), (106, 2418), (101, 15252), (97, 11040), (93, 7574), (89, 4767), (85, 1559), (80, 16168), (76, 11559), (72, 5549), (70, 1848), (67, 15878), (65, 10949), (64, 8206), (63, 5254)],
  [(125, 11323), (123, 1341), (120, 10851), (115, 14861), (111, 4039), (106, 13992), (102, 7559), (98, 2423), (93, 16410), (89, 12826), (85, 8875), (81, 4471), (76, 17472), (72, 10783), (70, 6742), (68, 2132), (65, 15161), (64, 12245), (63, 9119)],
  [(126, 11246), (124, 216), (121, 8795), (116, 11177), (111, 17196), (107, 7708), (103, 188), (98, 12367), (94, 7169), (90, 2748), (85, 16306), (81, 11144), (77, 5105), (72, 15989), (70, 11586), (68, 6610), (66, 970), (64, 16169), (63, 12855)],
  [(127, 12121), (124, 18143), (122, 7505), (117, 8122), (112, 12656), (108, 1854), (103, 11464), (99, 4322), (94, 16453), (90, 11151), (86, 5564), (81, 17892), (77, 11066), (73, 2870), (70, 16379), (68, 11011), (66, 4975), (65, 1673), (63, 16457)],
  [(128, 14057), (126, 640), (123, 7070), (118, 5764), (113, 8685), (108, 14742), (104, 4861), (99, 14879), (95, 7711), (91, 1452), (86, 13264), (82, 6427), (77, 17059), (73, 8030), (71, 2820), (68, 15334), (66, 8872), (65, 5354), (64, 1620)]]

set_option maxRecDepth 10000 in
def gcRow14 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(121, 4996), (118, 17313), (116, 12326), (112, 4645), (107, 17677), (103, 14334), (99, 12330), (95, 11229), (91, 10643), (87, 10514), (83, 9847), (79, 8585), (75, 6324), (71, 2612), (69, 51), (66, 15220), (64, 11433), (63, 9264), (62, 6888)],
  [(122, 16630), (120, 9383), (118, 3115), (113, 11447), (109, 4322), (104, 17536), (100, 14040), (96, 11590), (92, 9764), (88, 8493), (84, 6756), (80, 4486), (76, 1269), (71, 14942), (69, 11934), (67, 8363), (65, 4143), (64, 1759), (62, 17471)],
  [(124, 12555), (122, 3671), (119, 14162), (115, 1698), (110, 10635), (106, 3687), (101, 16743), (97, 12760), (93, 9532), (89, 6965), (85, 4010), (81, 588), (76, 14572), (72, 8882), (70, 5354), (68, 1268), (65, 14837), (64, 12198), (63, 9354)],
  [(126, 11411), (124, 612), (121, 9407), (116, 12201), (112, 363), (107, 9492), (103, 2343), (98, 14885), (94, 10064), (90, 6026), (86, 1685), (81, 15251), (77, 9674), (73, 2761), (70, 16932), (68, 12247), (66, 6917), (65, 3978), (64, 834)],
  [(127, 12127), (125, 246), (122, 8071), (117, 9196), (112, 14198), (108, 3863), (103, 13911), (99, 7218), (95, 1510), (90, 14963), (86, 9860), (82, 4400), (77, 16428), (73, 8837), (71, 4372), (68, 17654), (66, 11988), (65, 8882), (64, 5569)],
  [(128, 13822), (126, 762), (123, 7527), (118, 6836), (113, 10330), (108, 16927), (104, 7585), (99, 18128), (95, 11499), (91, 5791), (86, 18175), (82, 11942), (78, 4924), (73, 14909), (71, 10084), (69, 4705), (66, 16980), (65, 13693), (64, 10197)],
  [(129, 16601), (127, 2256), (124, 7850), (119, 5189), (114, 7043), (109, 12242), (105, 1653), (100, 11106), (96, 3463), (91, 15130), (87, 8344), (83, 1286), (78, 11773), (74, 2678), (71, 15768), (69, 10003), (67, 3590), (66, 107), (64, 14716)],
  [(131, 2461), (128, 4835), (125, 9143), (120, 4322), (115, 4396), (110, 8090), (105, 14439), (101, 4443), (96, 14012), (92, 6399), (87, 16987), (83, 9046), (79, 380), (74, 8753), (72, 3128), (69, 15249), (67, 8418), (66, 4725), (65, 821)]]

set_option maxRecDepth 10000 in
def gcRow15 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(124, 12555), (122, 3671), (119, 14162), (115, 1698), (110, 10635), (106, 3687), (101, 16743), (97, 12760), (93, 9532), (89, 6965), (85, 4010), (81, 588), (76, 14572), (72, 8882), (70, 5354), (68, 1268), (65, 14837), (64, 12198), (63, 9354)],
  [(126, 11468), (124, 746), (121, 9614), (116, 12540), (112, 833), (107, 10082), (103, 3057), (98, 15717), (94, 11019), (90, 7111), (86, 2903), (81, 16610), (77, 11184), (73, 4438), (71, 398), (68, 14109), (66, 8881), (65, 5996), (64, 2908)],
  [(128, 13718), (126, 834), (123, 7764), (118, 7378), (113, 11150), (108, 18012), (104, 8937), (100, 1467), (95, 13374), (91, 7938), (87, 2303), (82, 14669), (78, 7970), (74, 3), (71, 13667), (69, 8488), (67, 2676), (65, 17801), (64, 14423)],
  [(129, 16315), (127, 2203), (124, 8019), (119, 5758), (114, 7985), (109, 13537), (105, 3294), (100, 13082), (96, 5784), (91, 17798), (87, 11375), (83, 4700), (78, 15598), (74, 6951), (72, 1982), (69, 14774), (67, 8634), (66, 5295), (65, 1752)],
  [(131, 1891), (128, 4575), (125, 9169), (120, 4868), (115, 5417), (110, 9549), (105, 16328), (101, 6760), (96, 16754), (92, 9578), (88, 2314), (83, 13148), (79, 4991), (74, 13918), (72, 8591), (70, 2727), (67, 14534), (66, 11018), (65, 7298)],
  [(132, 6926), (129, 8063), (126, 11310), (121, 4777), (116, 3504), (111, 6107), (106, 11561), (102, 806), (97, 9748), (93, 1600), (88, 11738), (84, 3426), (79, 12762), (75, 2606), (72, 15196), (70, 8951), (68, 2075), (66, 16669), (65, 12758)],
  [(133, 13374), (130, 12793), (127, 14551), (122, 5574), (117, 2314), (112, 3258), (107, 7284), (102, 13545), (98, 3072), (93, 12190), (89, 3066), (84, 12149), (80, 2320), (75, 9628), (73, 3504), (70, 15148), (68, 7862), (67, 3948), (65, 18131)]]

set_option maxRecDepth 10000 in
def gcRow16 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(128, 13718), (126, 834), (123, 7764), (118, 7378), (113, 11150), (108, 18012), (104, 8937), (100, 1467), (95, 13374), (91, 7938), (87, 2303), (82, 14669), (78, 7970), (74, 3), (71, 13667), (69, 8488), (67, 2676), (65, 17801), (64, 14423)],
  [(131, 1709), (128, 4494), (125, 9183), (120, 5053), (115, 5758), (110, 10038), (105, 16954), (101, 7530), (96, 17660), (92, 10631), (88, 3515), (83, 14506), (79, 6515), (74, 15624), (72, 10395), (70, 4635), (67, 16553), (66, 13095), (65, 9435)],
  [(132, 6539), (129, 7838), (126, 11238), (121, 4977), (116, 3955), (111, 6787), (106, 12463), (102, 1931), (97, 11087), (93, 3164), (88, 13532), (84, 5461), (79, 15055), (75, 5180), (72, 17921), (70, 11835), (68, 5129), (67, 1511), (65, 15994)],
  [(133, 12676), (130, 12336), (127, 14316), (122, 5730), (117, 2823), (112, 4090), (107, 8432), (102, 14990), (98, 4828), (93, 14248), (89, 5445), (84, 14860), (80, 5385), (75, 13077), (73, 7160), (71, 722), (68, 11969), (67, 8179), (66, 4187)],
  [(135, 2163), (131, 18110), (129, 346), (123, 7389), (118, 2433), (113, 2004), (108, 4899), (103, 10206), (98, 17186), (94, 7315), (89, 15874), (85, 6116), (80, 14119), (76, 2723), (73, 14723), (71, 7906), (69, 475), (67, 14798), (66, 10619)],
  [(136, 11560), (133, 7264), (130, 5893), (124, 10058), (119, 2864), (114, 589), (109, 1924), (104, 5872), (99, 11653), (95, 685), (90, 8241), (85, 15850), (81, 4669), (76, 10729), (74, 4014), (71, 15089), (69, 7253), (68, 3072), (66, 16992)]]

set_option maxRecDepth 10000 in
def gcRow17 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(132, 6539), (129, 7838), (126, 11238), (121, 4977), (116, 3955), (111, 6787), (106, 12463), (102, 1931), (97, 11087), (93, 3164), (88, 13532), (84, 5461), (79, 15055), (75, 5180), (72, 17921), (70, 11835), (68, 5129), (67, 1511), (65, 15994)],
  [(133, 12590), (130, 12280), (127, 14287), (122, 5751), (117, 2887), (112, 4195), (107, 8575), (102, 15171), (98, 5047), (93, 14505), (89, 5741), (84, 15197), (80, 5766), (75, 13507), (73, 7615), (71, 1204), (68, 12480), (67, 8704), (66, 4729)],
  [(135, 1942), (131, 17955), (129, 251), (123, 7400), (118, 2537), (113, 2194), (108, 5170), (103, 10552), (98, 17614), (94, 7823), (89, 16462), (85, 6790), (80, 14883), (76, 3585), (73, 15638), (71, 8876), (69, 1504), (67, 15858), (66, 11712)],
  [(136, 11140), (133, 6956), (130, 5681), (124, 10018), (119, 2976), (114, 837), (109, 2301), (104, 6374), (99, 12277), (95, 1432), (90, 9115), (85, 16856), (81, 5815), (76, 12026), (74, 5393), (71, 16554), (69, 8808), (68, 4675), (67, 343)],
  [(138, 4083), (134, 15682), (131, 12482), (125, 13715), (120, 4287), (115, 197), (110, 20), (105, 2680), (100, 7335), (95, 13660), (91, 2024), (86, 8815), (81, 15181), (77, 2239), (74, 13494), (72, 5945), (69, 16096), (68, 11762), (67, 7229)]]

set_option maxRecDepth 10000 in
def gcRow18 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(135, 1942), (131, 17955), (129, 251), (123, 7400), (118, 2537), (113, 2194), (108, 5170), (103, 10552), (98, 17614), (94, 7823), (89, 16462), (85, 6790), (80, 14883), (76, 3585), (73, 15638), (71, 8876), (69, 1504), (67, 15858), (66, 11712)],
  [(136, 11002), (133, 6855), (130, 5612), (124, 10007), (119, 3014), (114, 921), (109, 2428), (104, 6542), (99, 12482), (95, 1681), (90, 9406), (85, 17191), (81, 6197), (76, 12458), (74, 5852), (71, 17041), (69, 9326), (68, 5209), (67, 893)],
  [(138, 3735), (134, 15422), (131, 12291), (125, 13650), (120, 4330), (115, 337), (110, 250), (105, 2997), (100, 7737), (95, 14148), (91, 2599), (86, 9480), (81, 15943), (77, 3105), (74, 14414), (72, 6924), (69, 17137), (68, 12836), (67, 8337)],
  [(139, 16734), (136, 7671), (133, 2327), (127, 265), (121, 6578), (116, 515), (110, 16953), (105, 18228), (101, 3415), (96, 8673), (91, 14369), (87, 1980), (82, 7536), (77, 12141), (75, 4734), (72, 15136), (70, 6645), (69, 2144), (67, 15747)]]

set_option maxRecDepth 10000 in
def gcRow19 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(138, 3735), (134, 15422), (131, 12291), (125, 13650), (120, 4330), (115, 337), (110, 250), (105, 2997), (100, 7737), (95, 14148), (91, 2599), (86, 9480), (81, 15943), (77, 3105), (74, 14414), (72, 6924), (69, 17137), (68, 12836), (67, 8337)],
  [(139, 16524), (136, 7505), (133, 2202), (127, 210), (121, 6580), (116, 569), (110, 17051), (106, 115), (101, 3608), (96, 8910), (91, 14652), (87, 2309), (82, 7915), (77, 12573), (75, 5194), (72, 15627), (70, 7168), (69, 2683), (67, 16303)],
  [(141, 13650), (138, 1544), (134, 11979), (128, 6270), (122, 9827), (117, 1613), (111, 16273), (106, 16049), (101, 18201), (97, 4043), (92, 8700), (87, 13668), (83, 52), (78, 3843), (75, 14348), (73, 6070), (70, 15510), (69, 10827), (68, 5948)]]

set_option maxRecDepth 10000 in
def gcRow20 : List (List (ℕ × ℕ)) :=
  [[],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(141, 13650), (138, 1544), (134, 11979), (128, 6270), (122, 9827), (117, 1613), (111, 16273), (106, 16049), (101, 18201), (97, 4043), (92, 8700), (87, 13668), (83, 52), (78, 3843), (75, 14348), (73, 6070), (70, 15510), (69, 10827), (68, 5948)],
  [(143, 13341), (139, 15817), (136, 5336), (129, 13614), (123, 14139), (118, 3578), (112, 16299), (107, 14458), (102, 15200), (97, 18084), (93, 3347), (88, 7301), (83, 11049), (78, 13964), (76, 5748), (73, 15362), (71, 6099), (70, 1218), (68, 14444)]]

/-- Angle certificates `(m, d)` at the grid nodes: angle `≥ m·π/180 + d/2^20`. -/
def gcert7 : List (List (List (ℕ × ℕ))) := [gcRow0, gcRow1, gcRow2, gcRow3, gcRow4, gcRow5, gcRow6, gcRow7, gcRow8, gcRow9, gcRow10, gcRow11, gcRow12, gcRow13, gcRow14, gcRow15, gcRow16, gcRow17, gcRow18, gcRow19, gcRow20]

end Thomson.Angle7


/-! # Degree 7, part D: integer cell check -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

def gq (L : List ℚ) (i : ℕ) : ℚ := L.getD i 0
def hi7 : ℚ := 1907 / 1000000
def gLo7 (m d : ℕ) : ℤ := ⌊((m : ℚ) * piLoQ / 180 + (d : ℚ) / 2 ^ 20) * SC⌋
def halfZ : ZI := ofQ (1 / 2) (1 / 2)
def ptZ (q : ℚ) : ZI := ofQ q q

def nodeX (qu qv qt : ℚ) : ZI := (ptZ qt).add ((ptZ qu).mul (ptZ qv)).neg
def nodeS2 (qu qv : ℚ) : ZI := (one.add ((ptZ qu).mul (ptZ qu)).neg).mul (one.add ((ptZ qv).mul (ptZ qv)).neg)
def nodeA (c : ZI) (δ : ZI) : ℤ :=
  if 0 ≤ c.lo then ((ZI.mk c.lo c.lo).mul (one.add ((δ.mul δ).mul halfZ).neg)).lo else c.lo
def nodeL (md : ℕ × ℕ) : ℤ :=
  nodeA (tb md.1).c (ptZ ((md.2 : ℚ) / 2 ^ 20)) - ((ZI.mk (tb md.1).s.hi (tb md.1).s.hi).mul (ptZ ((md.2 : ℚ) / 2 ^ 20))).hi
def cmpOK (X S2 : ZI) (L : ℤ) : Bool :=
  if 0 ≤ L then decide (X.hi ≤ 0) || decide (X.hi * X.hi * SC ≤ L * L * S2.lo)
  else decide (X.hi < 0) && decide (L * L * S2.hi ≤ X.hi * X.hi * SC)

/-- Certificate that the angle at a node is at least `m·π/180 + d/2^20`. -/
def nodeOK (qu qv qt : ℚ) (md : ℕ × ℕ) : Bool :=
  decide (md.1 + 1 ≤ 180) && (decide ((md.2 : ℚ) / 2 ^ 20 ≤ piLoQ / 180) &&
    cmpOK (nodeX qu qv qt) (nodeS2 qu qv) (nodeL md))

structure Col7 where
  qu0 : ℚ
  qu1 : ℚ
  qv0 : ℚ
  qv1 : ℚ
  U : ZI
  V : ZI
  uuu : List ZI
  uuv : List ZI
  uut : List ZI
  vvu : List ZI
  vvv : List ZI
  vvt : List ZI
  ttu : List ZI
  ttv : List ZI
  ttt : List ZI
  cD : List ZI
  cNU : List ZI
  cNV : List ZI
  cuu : List ZI
  cvv : List ZI
  ctt : List ZI
  l00 : List ZI
  l01 : List ZI
  l10 : List ZI
  l11 : List ZI

def mkCol (i j : ℕ) : Col7 :=
  let qu0 := gq gu7 i
  let qu1 := gq gu7 (i + 1)
  let qv0 := gq gu7 j
  let qv1 := gq gu7 (j + 1)
  let TU := zpw (ofQ qu0 qu1) 9
  let TV := zpw (ofQ qv0 qv1) 9
  let TUc := zpw (ptZ ((qu0 + qu1) / 2)) 9
  let TVc := zpw (ptZ ((qv0 + qv1) / 2)) 9
  let P0 := zpw (ptZ qu0) 9
  let P1 := zpw (ptZ qu1) 9
  let R0 := zpw (ptZ qv0) 9
  let R1 := zpw (ptZ qv1) 9
  ⟨qu0, qu1, qv0, qv1, ofQ qu0 qu1, ofQ qv0 qv1,
    colC Z3uuu TU TV, colC Z3uuv TU TV, colC Z3uut TU TV,
    colC Z3vvu TU TV, colC Z3vvv TU TV, colC Z3vvt TU TV,
    colC Z3ttu TU TV, colC Z3ttv TU TV, colC Z3ttt TU TV,
    colC ZDG TU TV, colC ZNU TU TV, colC ZNV TU TV,
    colC Z2uu TUc TVc, colC Z2vv TUc TVc, colC Z2tt TUc TVc,
    colC Z7 P0 R0, colC Z7 P0 R1, colC Z7 P1 R0, colC Z7 P1 R1⟩

def gc (i j k : ℕ) : ℕ × ℕ := ((gcert7.getD i []).getD j []).getD k (0, 0)

def nodeE (l : List ZI) (qt : ℚ) (md : ℕ × ℕ) : ℤ := (tEval l (zpw (ptZ qt) 9)).hi - gLo7 md.1 md.2

def mvT (A B C : ZI) (hU hV hT : ZI) : ℤ :=
  ((((ZI.mk (absM A) (absM A)).mul hU).add ((ZI.mk (absM B) (absM B)).mul hV)).add
    ((ZI.mk (absM C) (absM C)).mul hT)).hi

def skipChk (U V T : ZI) : Bool :=
  decide (0 < (T.add (U.mul V).neg).lo) &&
    decide (605284 * ((one.add (U.mul U).neg).mul (one.add (V.mul V).neg)).hi * SC ≤
      1000000 * (T.add (U.mul V).neg).lo * (T.add (U.mul V).neg).lo)

def cT (k : ℕ) : ZI := ofQ (gq gt7 k) (gq gt7 (k + 1))
def cTT (k : ℕ) : List ZI := zpw (cT k) 9
def cqU (c : Col7) : ZI := one.add (c.U.mul c.U).neg
def cqV (c : Col7) : ZI := one.add (c.V.mul c.V).neg
def cD (c : Col7) (k : ℕ) : ZI := tEval c.cD (cTT k)
def cSQ (c : Col7) (k : ℕ) : ZI := sqrtZ (cD c k)
def cdU (c : Col7) (k : ℕ) : ZI := (((cqU c).mul (cqU c)).mul (cD c k)).mul (cSQ c k)
def cdV (c : Col7) (k : ℕ) : ZI := (((cqV c).mul (cqV c)).mul (cD c k)).mul (cSQ c k)
def cdT (c : Col7) (k : ℕ) : ZI := (cD c k).mul (cSQ c k)
def cTTc (k : ℕ) : List ZI := zpw (ptZ ((gq gt7 k + gq gt7 (k + 1)) / 2)) 9
def chU (c : Col7) : ZI := ptZ ((c.qu1 - c.qu0) / 2)
def chV (c : Col7) : ZI := ptZ ((c.qv1 - c.qv0) / 2)
def chT (k : ℕ) : ZI := ptZ ((gq gt7 (k + 1) - gq gt7 k) / 2)
def cpUU (c : Col7) (k : ℕ) : ℤ := (tEval c.cuu (cTTc k)).lo -
  mvT (tEval c.uuu (cTT k)) (tEval c.uuv (cTT k)) (tEval c.uut (cTT k)) (chU c) (chV c) (chT k)
def cpVV (c : Col7) (k : ℕ) : ℤ := (tEval c.cvv (cTTc k)).lo -
  mvT (tEval c.vvu (cTT k)) (tEval c.vvv (cTT k)) (tEval c.vvt (cTT k)) (chU c) (chV c) (chT k)
def cpTT (c : Col7) (k : ℕ) : ℤ := (tEval c.ctt (cTTc k)).lo -
  mvT (tEval c.ttu (cTT k)) (tEval c.ttv (cTT k)) (tEval c.ttt (cTT k)) (chU c) (chV c) (chT k)
def cKU (c : Col7) (k : ℕ) : ℤ := max 0 (divUp (tEval c.cNU (cTT k)) (cdU c k) - cpUU c k)
def cKV (c : Col7) (k : ℕ) : ℤ := max 0 (divUp (tEval c.cNV (cTT k)) (cdV c k) - cpVV c k)
def cKT (c : Col7) (k : ℕ) : ℤ := max 0 (divUp ((c.U.mul c.V).add (cT k).neg) (cdT c k) - cpTT c k)
def cE (i j : ℕ) (c : Col7) (k : ℕ) : ℤ :=
  max (max (max (nodeE c.l00 (gq gt7 k) (gc i j k)) (nodeE c.l00 (gq gt7 (k + 1)) (gc i j (k + 1))))
           (max (nodeE c.l01 (gq gt7 k) (gc i (j + 1) k)) (nodeE c.l01 (gq gt7 (k + 1)) (gc i (j + 1) (k + 1)))))
      (max (max (nodeE c.l10 (gq gt7 k) (gc (i + 1) j k)) (nodeE c.l10 (gq gt7 (k + 1)) (gc (i + 1) j (k + 1))))
           (max (nodeE c.l11 (gq gt7 k) (gc (i + 1) (j + 1) k))
             (nodeE c.l11 (gq gt7 (k + 1)) (gc (i + 1) (j + 1) (k + 1)))))

def nodesOK (i j : ℕ) (c : Col7) (k : ℕ) : Bool :=
  nodeOK c.qu0 c.qv0 (gq gt7 k) (gc i j k) && (nodeOK c.qu0 c.qv0 (gq gt7 (k + 1)) (gc i j (k + 1)) &&
  (nodeOK c.qu0 c.qv1 (gq gt7 k) (gc i (j + 1) k) && (nodeOK c.qu0 c.qv1 (gq gt7 (k + 1)) (gc i (j + 1) (k + 1)) &&
  (nodeOK c.qu1 c.qv0 (gq gt7 k) (gc (i + 1) j k) && (nodeOK c.qu1 c.qv0 (gq gt7 (k + 1)) (gc (i + 1) j (k + 1)) &&
  (nodeOK c.qu1 c.qv1 (gq gt7 k) (gc (i + 1) (j + 1) k) &&
    nodeOK c.qu1 c.qv1 (gq gt7 (k + 1)) (gc (i + 1) (j + 1) (k + 1))))))))

def mainChk (i j : ℕ) (c : Col7) (k : ℕ) : Bool :=
  decide (0 < (cqU c).lo) && (decide (0 < (cqV c).lo) && (sqrtOK (cD c k) &&
  (decide (0 < (cdU c k).lo) && (decide (0 < (cdV c k).lo) && (decide (0 < (cdT c k).lo) &&
  (nodesOK i j c k &&
  decide ((cE i j c k : ℚ) + ((cKU c k : ℚ) * (c.qu1 - c.qu0) ^ 2 + (cKV c k : ℚ) * (c.qv1 - c.qv0) ^ 2 +
    (cKT c k : ℚ) * (gq gt7 (k + 1) - gq gt7 k) ^ 2) / 8 ≤ hi7 * SC)))))))

def cellChk (i j : ℕ) (c : Col7) (k : ℕ) : Bool := skipChk c.U c.V (cT k) || mainChk i j c k

def colOK (i j : ℕ) : Bool := (List.range nt7).all (cellChk i j (mkCol i j))

end Thomson.Angle7


/-! # Degree 7, part E: soundness of the integer checks -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

theorem ptI_mem (z : ℤ) : (ZI.mk z z).mem ((z : ℝ) / SC) := by
  have hS := SC_pos
  simp only [ZI.mem]; rw [div_mul_cancel₀ _ hS.ne']; exact ⟨le_rfl, le_rfl⟩

theorem ptZ_mem (q : ℚ) : (ptZ q).mem (q : ℝ) := ofQ_mem le_rfl le_rfl

theorem ofQ_mem' {lo hi : ℚ} {x : ℝ} (h : x ∈ Icc (lo : ℝ) hi) : (ofQ lo hi).mem x := ofQ_mem h.1 h.2

theorem one_sub_mem {U : ZI} {x : ℝ} (h : U.mem x) : (one.add (U.mul U).neg).mem (1 - x ^ 2) := by
  have := ZI.add_mem one_mem (ZI.neg_mem (ZI.mul_mem h h))
  rw [show (1 : ℝ) - x ^ 2 = 1 + -(x * x) by ring]; exact this

theorem lo_le {I : ZI} {x : ℝ} (h : I.mem x) : (I.lo : ℝ) ≤ x * SC := h.1
theorem le_hi {I : ZI} {x : ℝ} (h : I.mem x) : x * SC ≤ (I.hi : ℝ) := h.2

/-! ## Node certificates -/

theorem cmpOK_sound {X S2 : ZI} {L : ℤ} {x s : ℝ} (h : cmpOK X S2 L = true) (hX : X.mem x)
    (hS : S2.mem s) (hs : 0 ≤ s) : x ≤ (L : ℝ) / SC * √s := by
  have hSC := SC_pos
  obtain ⟨hx1, hx2⟩ := hX
  obtain ⟨hs1, hs2⟩ := hS
  have hq := Real.sq_sqrt hs
  have hq0 := Real.sqrt_nonneg s
  unfold cmpOK at h
  split_ifs at h with hL
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    have hL' : (0 : ℝ) ≤ L := by exact_mod_cast hL
    have hy : 0 ≤ (L : ℝ) / SC * √s := by positivity
    rcases le_or_gt x 0 with hx0 | hx0
    · linarith
    rcases h with h1 | h2
    · have : (X.hi : ℝ) ≤ 0 := by exact_mod_cast h1
      have : 0 < x * SC := mul_pos hx0 hSC
      linarith
    · have h2' : (X.hi : ℝ) * X.hi * SC ≤ L * L * S2.lo := by exact_mod_cast h2
      have hxs : 0 < x * SC := mul_pos hx0 hSC
      have a1 : (x * SC) ^ 2 ≤ (X.hi : ℝ) ^ 2 := pow_le_pow_left₀ hxs.le hx2 2
      have a2 : (L : ℝ) * L * S2.lo ≤ L * L * (s * SC) :=
        mul_le_mul_of_nonneg_left hs1 (mul_nonneg hL' hL')
      have a3' : (X.hi : ℝ) ^ 2 * SC ≤ (L * L * s) * SC := by nlinarith
      have a3 : (X.hi : ℝ) ^ 2 ≤ L * L * s := le_of_mul_le_mul_right a3' hSC
      have key : x ^ 2 ≤ ((L : ℝ) / SC * √s) ^ 2 := by
        rw [mul_pow, div_pow, hq, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    have hL' : (L : ℝ) < 0 := by push_neg at hL; exact_mod_cast hL
    have h1' : (X.hi : ℝ) < 0 := by exact_mod_cast h1
    have h2' : (L : ℝ) * L * S2.hi ≤ X.hi * X.hi * SC := by exact_mod_cast h2
    have hxs : x * SC < 0 := lt_of_le_of_lt hx2 h1'
    have hx0 : x < 0 := by
      by_contra hc; push_neg at hc
      have : 0 ≤ x * SC := mul_nonneg hc hSC.le
      linarith
    have a1 : (X.hi : ℝ) ^ 2 ≤ (x * SC) ^ 2 := by nlinarith
    have a2 : (L : ℝ) * L * (s * SC) ≤ L * L * S2.hi :=
      mul_le_mul_of_nonneg_left hs2 (mul_self_nonneg _)
    have a3' : (L * L * s : ℝ) * SC ≤ (X.hi : ℝ) ^ 2 * SC := by nlinarith
    have a3 : (L : ℝ) * L * s ≤ (X.hi : ℝ) ^ 2 := le_of_mul_le_mul_right a3' hSC
    have key : ((L : ℝ) / SC * √s) ^ 2 ≤ x ^ 2 := by
      rw [mul_pow, div_pow, hq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have hy : (L : ℝ) / SC * √s ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ hq0
      exact div_nonpos_of_nonpos_of_nonneg hL'.le hSC.le
    nlinarith

theorem nodeL_le {md : ℕ × ℕ} (hm : md.1 ≤ 180) (hd0 : ((md.2 : ℝ) / 2 ^ 20) ≤ π / 180) :
    (nodeL md : ℝ) / SC ≤ cos ((md.1 : ℝ) * π / 180 + (md.2 : ℝ) / 2 ^ 20) := by
  have hSC := SC_pos
  set θ := (md.1 : ℝ) * π / 180 with hθ
  set δ := (md.2 : ℝ) / 2 ^ 20 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hpi := Real.pi_pos
  have hδ1 : δ ≤ 1 := by
    have : π / 180 ≤ 1 := by have := Real.pi_lt_four; linarith
    linarith
  have hcs := tb_mem md.1 hm
  have hc := hcs.1
  have hs := hcs.2
  have hδm : (ptZ ((md.2 : ℚ) / 2 ^ 20)).mem δ := by
    have := ptZ_mem ((md.2 : ℚ) / 2 ^ 20); push_cast at this; exact this
  have hθ0 : 0 ≤ θ := by positivity
  have hθπ : θ ≤ π := by
    have : (md.1 : ℝ) ≤ 180 := by exact_mod_cast hm
    rw [hθ]; rw [div_le_iff₀ (by norm_num)]; nlinarith
  have hsin0 : 0 ≤ sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ
  have hcd1 : 1 - δ ^ 2 / 2 ≤ cos δ := Real.one_sub_sq_div_two_le_cos
  have hcd2 : cos δ ≤ 1 := Real.cos_le_one δ
  have hsd1 : sin δ ≤ δ := Real.sin_le hδ0
  have hsd0 : 0 ≤ sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  have hcd0 : 0 ≤ 1 - δ ^ 2 / 2 := by nlinarith
  -- the cosine part
  have hA : (nodeA (tb md.1).c (ptZ ((md.2 : ℚ) / 2 ^ 20)) : ℝ) / SC ≤ cos θ * cos δ := by
    unfold nodeA
    split_ifs with h0
    · have hm1 := ZI.mul_mem (ptI_mem (tb md.1).c.lo)
        (ZI.add_mem one_mem (ZI.neg_mem (ZI.mul_mem (ZI.mul_mem hδm hδm) (show halfZ.mem ((1 / 2 : ℚ) : ℝ) from ptZ_mem (1 / 2)))))
      have e1 := lo_le hm1
      have hcl : ((tb md.1).c.lo : ℝ) / SC ≤ cos θ := by
        rw [div_le_iff₀ hSC]; exact hc.1
      have hcl0 : (0 : ℝ) ≤ ((tb md.1).c.lo : ℝ) / SC := by
        apply div_nonneg _ hSC.le; exact_mod_cast h0
      have : ((tb md.1).c.lo : ℝ) / SC * (1 + -(δ * δ * ((1 / 2 : ℚ) : ℝ))) ≤ cos θ * cos δ := by
        have e2 : (1 + -(δ * δ * ((1 / 2 : ℚ) : ℝ))) = 1 - δ ^ 2 / 2 := by push_cast; ring
        rw [e2]
        exact mul_le_mul hcl hcd1 hcd0 (le_trans hcl0 hcl)
      rw [div_le_iff₀ hSC]; nlinarith
    · push_neg at h0
      have hcl : ((tb md.1).c.lo : ℝ) / SC < 0 := by
        apply div_neg_of_neg_of_pos _ hSC; exact_mod_cast h0
      have hcl' : ((tb md.1).c.lo : ℝ) / SC ≤ cos θ := by
        rw [div_le_iff₀ hSC]; exact hc.1
      rcases le_or_gt 0 (cos θ) with hc0 | hc0
      · have : 0 ≤ cos θ * cos δ := mul_nonneg hc0 (le_trans hcd0 hcd1)
        linarith
      · have : cos θ ≤ cos θ * cos δ := by nlinarith
        linarith
  -- the sine part
  have hB : sin θ * sin δ ≤ (((ZI.mk (tb md.1).s.hi (tb md.1).s.hi).mul (ptZ ((md.2 : ℚ) / 2 ^ 20))).hi : ℝ) / SC := by
    have hm1 := ZI.mul_mem (ptI_mem (tb md.1).s.hi) hδm
    have e1 := le_hi hm1
    have hsh : sin θ ≤ ((tb md.1).s.hi : ℝ) / SC := by
      rw [le_div_iff₀ hSC]; exact hs.2
    have : sin θ * sin δ ≤ ((tb md.1).s.hi : ℝ) / SC * δ :=
      mul_le_mul hsh hsd1 hsd0 (le_trans hsin0 hsh)
    rw [le_div_iff₀ hSC]; nlinarith
  have hcos : cos (θ + δ) = cos θ * cos δ - sin θ * sin δ := Real.cos_add θ δ
  rw [hcos]
  unfold nodeL
  push_cast
  rw [sub_div]
  linarith

theorem nodeOK_sound {qu qv qt : ℚ} {md : ℕ × ℕ} (h : nodeOK qu qv qt md = true)
    (hS : 0 < (1 - (qu : ℝ) ^ 2) * (1 - (qv : ℝ) ^ 2)) :
    (md.1 : ℝ) * π / 180 + (md.2 : ℝ) / 2 ^ 20 ≤ gam qu qv qt := by
  unfold nodeOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, hd, hc⟩ := h
  have hSC := SC_pos
  have hpi := Real.pi_pos
  have hd' : ((md.2 : ℝ) / 2 ^ 20) ≤ π / 180 := by
    have h1 : (((md.2 : ℚ) / 2 ^ 20 : ℚ) : ℝ) ≤ ((piLoQ / 180 : ℚ) : ℝ) := by exact_mod_cast hd
    have h2 := pi_lo'
    simp only [piLoQ] at h1
    push_cast at h1 h2
    linarith
  have hL := nodeL_le (md := md) (by omega) hd'
  set θ := (md.1 : ℝ) * π / 180 + (md.2 : ℝ) / 2 ^ 20 with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθπ : θ ≤ π := by
    have : ((md.1 : ℕ) : ℝ) + 1 ≤ 180 := by exact_mod_cast hm
    have : (md.1 : ℝ) * π / 180 + π / 180 ≤ π := by
      rw [← add_div, div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  set u : ℝ := (qu : ℝ)
  set v : ℝ := (qv : ℝ)
  set t : ℝ := (qt : ℝ)
  have hX : (nodeX qu qv qt).mem (t - u * v) := by
    rw [sub_eq_add_neg]; exact ZI.add_mem (ptZ_mem qt) (ZI.neg_mem (ZI.mul_mem (ptZ_mem qu) (ptZ_mem qv)))
  have hS2 : (nodeS2 qu qv).mem ((1 - u ^ 2) * (1 - v ^ 2)) :=
    ZI.mul_mem (one_sub_mem (ptZ_mem qu)) (one_sub_mem (ptZ_mem qv))
  have hcmp := cmpOK_sound hc hX hS2 hS.le
  have hsq : 0 < √((1 - u ^ 2) * (1 - v ^ 2)) := Real.sqrt_pos.mpr hS
  have hC : (t - u * v) / √((1 - u ^ 2) * (1 - v ^ 2)) ≤ cos θ := by
    rw [div_le_iff₀ hsq]
    calc t - u * v ≤ (nodeL md : ℝ) / SC * √((1 - u ^ 2) * (1 - v ^ 2)) := hcmp
      _ ≤ cos θ * √((1 - u ^ 2) * (1 - v ^ 2)) := mul_le_mul_of_nonneg_right hL hsq.le
  have := Real.antitone_arccos hC
  rw [Real.arccos_cos hθ0 hθπ] at this
  exact this

theorem gLo7_le (m d : ℕ) : ((gLo7 m d : ℤ) : ℝ) / SC ≤ (m : ℝ) * π / 180 + (d : ℝ) / 2 ^ 20 := by
  have hSC := SC_pos
  have f : ((gLo7 m d : ℤ) : ℝ) ≤ ((((m : ℚ) * piLoQ / 180 + (d : ℚ) / 2 ^ 20) * SC : ℚ) : ℝ) := by
    unfold gLo7; exact_mod_cast Int.floor_le _
  have hp := pi_lo'
  simp only [piLoQ] at f
  push_cast at f hp
  rw [div_le_iff₀ hSC]
  have : (m : ℝ) * (3141592 / 1000000) / 180 ≤ (m : ℝ) * π / 180 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg m)
  nlinarith

/-! ## The skip test -/

theorem skipChk_sound {U V T : ZI} {u v t : ℝ} (h : skipChk U V T = true) (hu : U.mem u) (hv : V.mem v)
    (ht : T.mem t) :
    778 / 1000 * √((1 - u ^ 2) * (1 - v ^ 2)) ≤ t - u * v := by
  unfold skipChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hSC := SC_pos
  have hX : (T.add (U.mul V).neg).mem (t - u * v) := by
    rw [sub_eq_add_neg]; exact ZI.add_mem ht (ZI.neg_mem (ZI.mul_mem hu hv))
  have hS2 := ZI.mul_mem (one_sub_mem hu) (one_sub_mem hv)
  have hxl := lo_le hX
  have hsh := le_hi hS2
  have h1' : (0 : ℝ) < (T.add (U.mul V).neg).lo := by exact_mod_cast h1
  have h2' : (605284 : ℝ) * ((one.add (U.mul U).neg).mul (one.add (V.mul V).neg)).hi * SC ≤
      1000000 * (T.add (U.mul V).neg).lo * (T.add (U.mul V).neg).lo := by exact_mod_cast h2
  have hxs : 0 < (t - u * v) * SC := lt_of_lt_of_le h1' hxl
  have hx0 : 0 < t - u * v := by
    by_contra hc; push_neg at hc
    have : (t - u * v) * SC ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hSC.le
    linarith
  have key : (778 / 1000) ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2)) ≤ (t - u * v) ^ 2 := by
    have a1 : ((T.add (U.mul V).neg).lo : ℝ) ^ 2 ≤ ((t - u * v) * SC) ^ 2 := pow_le_pow_left₀ h1'.le hxl 2
    have a2 : (605284 : ℝ) * ((1 - u ^ 2) * (1 - v ^ 2) * SC) * SC ≤
        605284 * ((one.add (U.mul U).neg).mul (one.add (V.mul V).neg)).hi * SC := by
      have := mul_le_mul_of_nonneg_left hsh (show (0:ℝ) ≤ 605284 by norm_num)
      nlinarith
    have k1 : (778 / 1000) ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2)) * (SC * SC) ≤ (t - u * v) ^ 2 * (SC * SC) := by
      nlinarith
    exact le_of_mul_le_mul_right k1 (mul_pos hSC hSC)
  have e : 778 / 1000 * √((1 - u ^ 2) * (1 - v ^ 2)) =
      √((778 / 1000) ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2))) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ (778 / 1000) ^ 2),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 778 / 1000)]
  rw [e]
  calc √((778 / 1000) ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2))) ≤ √((t - u * v) ^ 2) := Real.sqrt_le_sqrt key
    _ = t - u * v := Real.sqrt_sq hx0.le

end Thomson.Angle7


/-! # Degree 7, part F: soundness of the cell check -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

/-- What a column record has to satisfy. -/
structure ColV (c : Col7) : Prop where
  hU : c.U = ofQ c.qu0 c.qu1
  hV : c.V = ofQ c.qv0 c.qv1
  box : ∀ {x y z : ℝ} {T : ZI}, c.U.mem x → c.V.mem y → T.mem z →
    (tEval c.uuu (zpw T 9)).mem (uev Q3uuu x y z) ∧ (tEval c.uuv (zpw T 9)).mem (uev Q3uuv x y z) ∧
    (tEval c.uut (zpw T 9)).mem (uev Q3uut x y z) ∧ (tEval c.vvu (zpw T 9)).mem (uev Q3vvu x y z) ∧
    (tEval c.vvv (zpw T 9)).mem (uev Q3vvv x y z) ∧ (tEval c.vvt (zpw T 9)).mem (uev Q3vvt x y z) ∧
    (tEval c.ttu (zpw T 9)).mem (uev Q3ttu x y z) ∧ (tEval c.ttv (zpw T 9)).mem (uev Q3ttv x y z) ∧
    (tEval c.ttt (zpw T 9)).mem (uev Q3ttt x y z) ∧ (tEval c.cD (zpw T 9)).mem (uev DGp x y z) ∧
    (tEval c.cNU (zpw T 9)).mem (uev NUp x y z) ∧ (tEval c.cNV (zpw T 9)).mem (uev NVp x y z)
  cen : ∀ {z : ℝ} {T : ZI}, T.mem z →
    (tEval c.cuu (zpw T 9)).mem (uev Q2uu (((c.qu0 + c.qu1) / 2 : ℚ) : ℝ) (((c.qv0 + c.qv1) / 2 : ℚ) : ℝ) z) ∧
    (tEval c.cvv (zpw T 9)).mem (uev Q2vv (((c.qu0 + c.qu1) / 2 : ℚ) : ℝ) (((c.qv0 + c.qv1) / 2 : ℚ) : ℝ) z) ∧
    (tEval c.ctt (zpw T 9)).mem (uev Q2tt (((c.qu0 + c.qu1) / 2 : ℚ) : ℝ) (((c.qv0 + c.qv1) / 2 : ℚ) : ℝ) z)
  lines : ∀ {z : ℝ} {T : ZI}, T.mem z →
    (tEval c.l00 (zpw T 9)).mem (uev P7 c.qu0 c.qv0 z) ∧ (tEval c.l01 (zpw T 9)).mem (uev P7 c.qu0 c.qv1 z) ∧
    (tEval c.l10 (zpw T 9)).mem (uev P7 c.qu1 c.qv0 z) ∧ (tEval c.l11 (zpw T 9)).mem (uev P7 c.qu1 c.qv1 z)

theorem mkCol_valid (i j : ℕ) : ColV (mkCol i j) where
  hU := rfl
  hV := rfl
  box := fun hx hy hz =>
    ⟨col_mem' hZ3uuu hE3uuu hx hy hz, col_mem' hZ3uuv hE3uuv hx hy hz, col_mem' hZ3uut hE3uut hx hy hz,
     col_mem' hZ3vvu hE3vvu hx hy hz, col_mem' hZ3vvv hE3vvv hx hy hz, col_mem' hZ3vvt hE3vvt hx hy hz,
     col_mem' hZ3ttu hE3ttu hx hy hz, col_mem' hZ3ttv hE3ttv hx hy hz, col_mem' hZ3ttt hE3ttt hx hy hz,
     col_mem' hZDG hEDG hx hy hz, col_mem' hZNU hENU hx hy hz, col_mem' hZNV hENV hx hy hz⟩
  cen := fun hz =>
    ⟨col_mem' hZ2uu hE2uu (ptZ_mem _) (ptZ_mem _) hz, col_mem' hZ2vv hE2vv (ptZ_mem _) (ptZ_mem _) hz,
     col_mem' hZ2tt hE2tt (ptZ_mem _) (ptZ_mem _) hz⟩
  lines := fun hz =>
    ⟨col_mem' hZ7 hE7 (ptZ_mem _) (ptZ_mem _) hz, col_mem' hZ7 hE7 (ptZ_mem _) (ptZ_mem _) hz,
     col_mem' hZ7 hE7 (ptZ_mem _) (ptZ_mem _) hz, col_mem' hZ7 hE7 (ptZ_mem _) (ptZ_mem _) hz⟩

theorem abs_le_half {a b x : ℝ} (hx : x ∈ Icc a b) : |x - (a + b) / 2| ≤ (b - a) / 2 := by
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

theorem mid_mem {a b : ℝ} (h : a ≤ b) : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩

theorem absM_div {I : ZI} {x : ℝ} (h : I.mem x) : |x| ≤ (absM I : ℝ) / SC := by
  rw [le_div_iff₀ SC_pos]; exact absM_bound h

/-- The mean-value term of the check bounds the variation inside the cell. -/
theorem mvT_bound (A B C : ZI) {HU HV HT : ZI} {hu hv ht : ℝ} (mU : HU.mem hu) (mV : HV.mem hv)
    (mT : HT.mem ht) :
    ((absM A : ℝ) / SC * hu + (absM B : ℝ) / SC * hv + (absM C : ℝ) / SC * ht) * SC ≤
      (mvT A B C HU HV HT : ℝ) := by
  have m1 := ZI.mul_mem (ptI_mem (absM A)) mU
  have m2 := ZI.mul_mem (ptI_mem (absM B)) mV
  have m3 := ZI.mul_mem (ptI_mem (absM C)) mT
  exact le_hi (ZI.add_mem (ZI.add_mem m1 m2) m3)

/-- Lower bound for a second-derivative polynomial from its centre value and third derivatives. -/
theorem second_lower (Q Qu Qv Qt : List UMono) (hQu : Qu = nz (udu Q)) (hQv : Qv = nz (udv Q))
    (hQt : Qt = nz (udt Q)) {u0 u1 v0 v1 t0 t1 Mu Mv Mt : ℝ}
    (bu : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1, |uev Qu x y z| ≤ Mu)
    (bv : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1, |uev Qv x y z| ≤ Mv)
    (bt : ∀ x ∈ Icc u0 u1, ∀ y ∈ Icc v0 v1, ∀ z ∈ Icc t0 t1, |uev Qt x y z| ≤ Mt)
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hMt : 0 ≤ Mt)
    {x y z : ℝ} (hx : x ∈ Icc u0 u1) (hy : y ∈ Icc v0 v1) (hz : z ∈ Icc t0 t1) :
    uev Q ((u0 + u1) / 2) ((v0 + v1) / 2) ((t0 + t1) / 2) -
      (Mu * ((u1 - u0) / 2) + Mv * ((v1 - v0) / 2) + Mt * ((t1 - t0) / 2)) ≤ uev Q x y z := by
  have hu : u0 ≤ u1 := le_trans hx.1 hx.2
  have hv : v0 ≤ v1 := le_trans hy.1 hy.2
  have ht : t0 ≤ t1 := le_trans hz.1 hz.2
  have := mv3 (uev Q) (uev Qu) (uev Qv) (uev Qt)
    (fun a b c => by rw [hQu]; exact nz_hasDerivAt_u Q a b c)
    (fun a b c => by rw [hQv]; exact nz_hasDerivAt_v Q a b c)
    (fun a b c => by rw [hQt]; exact nz_hasDerivAt_t Q a b c)
    bu bv bt (mid_mem hu) (mid_mem hv) (mid_mem ht) hx hy hz
  have e1 := mul_le_mul_of_nonneg_left (abs_le_half hx) hMu
  have e2 := mul_le_mul_of_nonneg_left (abs_le_half hy) hMv
  have e3 := mul_le_mul_of_nonneg_left (abs_le_half hz) hMt
  linarith

theorem absM_nonneg (I : ZI) {x : ℝ} (h : I.mem x) : (0 : ℝ) ≤ (absM I : ℝ) / SC :=
  le_trans (abs_nonneg x) (absM_div h)

end Thomson.Angle7

namespace Thomson.Angle7
open Real Set Thomson.AngleCert

section cellproofs
variable {c : Col7} {k : ℕ}

theorem box_U (hc : ColV c) {x : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1) : c.U.mem x := by
  rw [hc.hU]; exact ofQ_mem' hx
theorem box_V (hc : ColV c) {y : ℝ} (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1) : c.V.mem y := by
  rw [hc.hV]; exact ofQ_mem' hy
theorem box_T {z : ℝ} (hz : z ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1))) : (cT k).mem z := ofQ_mem' hz

theorem qU_mem (hc : ColV c) {x : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1) : (cqU c).mem (1 - x ^ 2) :=
  one_sub_mem (box_U hc hx)
theorem qV_mem (hc : ColV c) {y : ℝ} (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1) : (cqV c).mem (1 - y ^ 2) :=
  one_sub_mem (box_V hc hy)

theorem qU_pos (hc : ColV c) (hq : 0 < (cqU c).lo) {x : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1) : 0 < 1 - x ^ 2 := by
  have h1 : ((cqU c).lo : ℝ) ≤ (1 - x ^ 2) * SC := lo_le (qU_mem hc hx)
  have h2 : (0 : ℝ) < (cqU c).lo := by exact_mod_cast hq
  have := SC_pos
  by_contra hn; push_neg at hn
  have : (1 - x ^ 2) * SC ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn this.le
  linarith
theorem qV_pos (hc : ColV c) (hq : 0 < (cqV c).lo) {y : ℝ} (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1) : 0 < 1 - y ^ 2 := by
  have h1 : ((cqV c).lo : ℝ) ≤ (1 - y ^ 2) * SC := lo_le (qV_mem hc hy)
  have h2 : (0 : ℝ) < (cqV c).lo := by exact_mod_cast hq
  have := SC_pos
  by_contra hn; push_neg at hn
  have : (1 - y ^ 2) * SC ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn this.le
  linarith

theorem D_mem (hc : ColV c) {x y z : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1) (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1)
    (hz : z ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1))) : (cD c k).mem (Dg x y z) := by
  have := (hc.box (box_U hc hx) (box_V hc hy) (box_T hz)).2.2.2.2.2.2.2.2.2.1
  rw [DGp_eq] at this; exact this

theorem D_facts (hc : ColV c) (hs : sqrtOK (cD c k) = true) {x y z : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1)
    (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1) (hz : z ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1))) :
    (cSQ c k).mem (√(Dg x y z)) ∧ 0 < Dg x y z :=
  let h := sqrtZ_mem hs (D_mem hc hx hy hz)
  ⟨h.1, h.2.2⟩

theorem KU_sound (hc : ColV c) (hq : 0 < (cqU c).lo) (hq' : 0 < (cqV c).lo) (hs : sqrtOK (cD c k) = true)
    (hd : 0 < (cdU c k).lo) {x y z : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1) (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1)
    (hz : z ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1))) :
    -((cKU c k : ℝ) / SC) ≤ uev Q2uu x y z - gUU x y z := by
  have hSC := SC_pos
  obtain ⟨hSQ, hD0⟩ := D_facts hc hs hx hy hz
  have hden : (cdU c k).mem ((1 - x ^ 2) * (1 - x ^ 2) * Dg x y z * √(Dg x y z)) :=
    ZI.mul_mem (ZI.mul_mem (ZI.mul_mem (qU_mem hc hx) (qU_mem hc hx)) (D_mem hc hx hy hz)) hSQ
  have hN : (tEval c.cNU (cTT k)).mem (Nuu x y z) := by
    have := (hc.box (box_U hc hx) (box_V hc hy) (box_T hz)).2.2.2.2.2.2.2.2.2.2.1
    rw [NUp_eq] at this; exact this
  have hg : gUU x y z = Nuu x y z / ((1 - x ^ 2) * (1 - x ^ 2) * Dg x y z * √(Dg x y z)) := by
    unfold gUU; congr 1; ring
  have hup := divUp_le hN hden hd
  rw [← hg] at hup
  have bnd : ∀ (A : ZI) (Q : List UMono), (∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), A.mem (uev Q x' y' z')) →
      ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), |uev Q x' y' z'| ≤ (absM A : ℝ) / SC :=
    fun A Q h x' hx' y' hy' z' hz' => absM_div (h x' hx' y' hy' z' hz')
  have m1 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.uuu (cTT k)).mem (uev Q3uuu x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).1
  have m2 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.uuv (cTT k)).mem (uev Q3uuv x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.1
  have m3 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.uut (cTT k)).mem (uev Q3uut x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.2.1
  have hl := second_lower Q2uu Q3uuu Q3uuv Q3uut rfl rfl rfl (bnd _ _ m1) (bnd _ _ m2) (bnd _ _ m3)
    (absM_nonneg _ (m1 x hx y hy z hz)) (absM_nonneg _ (m2 x hx y hy z hz)) (absM_nonneg _ (m3 x hx y hy z hz))
    hx hy hz
  have hcen := (hc.cen (ptZ_mem ((gq gt7 k + gq gt7 (k + 1)) / 2))).1
  have hcl : ((tEval c.cuu (cTTc k)).lo : ℝ) ≤
      uev Q2uu (((c.qu0 + c.qu1) / 2 : ℚ) : ℝ) (((c.qv0 + c.qv1) / 2 : ℚ) : ℝ)
        (((gq gt7 k + gq gt7 (k + 1)) / 2 : ℚ) : ℝ) * SC := lo_le hcen
  have hmv := mvT_bound (tEval c.uuu (cTT k)) (tEval c.uuv (cTT k)) (tEval c.uut (cTT k))
    (show (chU c).mem (((c.qu1 - c.qu0) / 2 : ℚ) : ℝ) from ptZ_mem _)
    (show (chV c).mem (((c.qv1 - c.qv0) / 2 : ℚ) : ℝ) from ptZ_mem _)
    (show (chT k).mem (((gq gt7 (k + 1) - gq gt7 k) / 2 : ℚ) : ℝ) from ptZ_mem _)
  have hK : ((divUp (tEval c.cNU (cTT k)) (cdU c k) - cpUU c k : ℤ) : ℝ) ≤ (cKU c k : ℝ) := by
    unfold cKU; push_cast; exact le_max_right _ _
  unfold cpUU at hK
  push_cast at hK hcl hmv
  have hl' := mul_le_mul_of_nonneg_right hl hSC.le
  rw [← neg_div, div_le_iff₀ hSC]
  linarith

theorem KV_sound (hc : ColV c) (hq : 0 < (cqU c).lo) (hq' : 0 < (cqV c).lo) (hs : sqrtOK (cD c k) = true)
    (hd : 0 < (cdV c k).lo) {x y z : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1) (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1)
    (hz : z ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1))) :
    -((cKV c k : ℝ) / SC) ≤ uev Q2vv x y z - gUU y x z := by
  have hSC := SC_pos
  obtain ⟨hSQ, hD0⟩ := D_facts hc hs hx hy hz
  have hden : (cdV c k).mem ((1 - y ^ 2) * (1 - y ^ 2) * Dg x y z * √(Dg x y z)) :=
    ZI.mul_mem (ZI.mul_mem (ZI.mul_mem (qV_mem hc hy) (qV_mem hc hy)) (D_mem hc hx hy hz)) hSQ
  have hN : (tEval c.cNV (cTT k)).mem (Nuu y x z) := by
    have := (hc.box (box_U hc hx) (box_V hc hy) (box_T hz)).2.2.2.2.2.2.2.2.2.2.2
    rw [NVp_eq] at this; exact this
  have hg : gUU y x z = Nuu y x z / ((1 - y ^ 2) * (1 - y ^ 2) * Dg x y z * √(Dg x y z)) := by
    unfold gUU; rw [Dg_symm y x z]; congr 1; ring
  have hup := divUp_le hN hden hd
  rw [← hg] at hup
  have bnd : ∀ (A : ZI) (Q : List UMono), (∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), A.mem (uev Q x' y' z')) →
      ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), |uev Q x' y' z'| ≤ (absM A : ℝ) / SC :=
    fun A Q h x' hx' y' hy' z' hz' => absM_div (h x' hx' y' hy' z' hz')
  have m1 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.vvu (cTT k)).mem (uev Q3vvu x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.2.2.1
  have m2 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.vvv (cTT k)).mem (uev Q3vvv x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.2.2.2.1
  have m3 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.vvt (cTT k)).mem (uev Q3vvt x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.2.2.2.2.1
  have hl := second_lower Q2vv Q3vvu Q3vvv Q3vvt rfl rfl rfl (bnd _ _ m1) (bnd _ _ m2) (bnd _ _ m3)
    (absM_nonneg _ (m1 x hx y hy z hz)) (absM_nonneg _ (m2 x hx y hy z hz)) (absM_nonneg _ (m3 x hx y hy z hz))
    hx hy hz
  have hcen := (hc.cen (ptZ_mem ((gq gt7 k + gq gt7 (k + 1)) / 2))).2.1
  have hcl : ((tEval c.cvv (cTTc k)).lo : ℝ) ≤
      uev Q2vv (((c.qu0 + c.qu1) / 2 : ℚ) : ℝ) (((c.qv0 + c.qv1) / 2 : ℚ) : ℝ)
        (((gq gt7 k + gq gt7 (k + 1)) / 2 : ℚ) : ℝ) * SC := lo_le hcen
  have hmv := mvT_bound (tEval c.vvu (cTT k)) (tEval c.vvv (cTT k)) (tEval c.vvt (cTT k))
    (show (chU c).mem (((c.qu1 - c.qu0) / 2 : ℚ) : ℝ) from ptZ_mem _)
    (show (chV c).mem (((c.qv1 - c.qv0) / 2 : ℚ) : ℝ) from ptZ_mem _)
    (show (chT k).mem (((gq gt7 (k + 1) - gq gt7 k) / 2 : ℚ) : ℝ) from ptZ_mem _)
  have hK : ((divUp (tEval c.cNV (cTT k)) (cdV c k) - cpVV c k : ℤ) : ℝ) ≤ (cKV c k : ℝ) := by
    unfold cKV; push_cast; exact le_max_right _ _
  unfold cpVV at hK
  push_cast at hK hcl hmv
  have hl' := mul_le_mul_of_nonneg_right hl hSC.le
  rw [← neg_div, div_le_iff₀ hSC]
  linarith

theorem KT_sound (hc : ColV c) (hq : 0 < (cqU c).lo) (hq' : 0 < (cqV c).lo) (hs : sqrtOK (cD c k) = true)
    (hd : 0 < (cdT c k).lo) {x y z : ℝ} (hx : x ∈ Icc (c.qu0 : ℝ) c.qu1) (hy : y ∈ Icc (c.qv0 : ℝ) c.qv1)
    (hz : z ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1))) :
    -((cKT c k : ℝ) / SC) ≤ uev Q2tt x y z - gTT x y z := by
  have hSC := SC_pos
  obtain ⟨hSQ, hD0⟩ := D_facts hc hs hx hy hz
  have hden : (cdT c k).mem (Dg x y z * √(Dg x y z)) := ZI.mul_mem (D_mem hc hx hy hz) hSQ
  have hN : ((c.U.mul c.V).add (cT k).neg).mem (x * y - z) := by
    rw [sub_eq_add_neg]; exact ZI.add_mem (ZI.mul_mem (box_U hc hx) (box_V hc hy)) (ZI.neg_mem (box_T hz))
  have hg : gTT x y z = (x * y - z) / (Dg x y z * √(Dg x y z)) := rfl
  have hup := divUp_le hN hden hd
  rw [← hg] at hup
  have bnd : ∀ (A : ZI) (Q : List UMono), (∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), A.mem (uev Q x' y' z')) →
      ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), |uev Q x' y' z'| ≤ (absM A : ℝ) / SC :=
    fun A Q h x' hx' y' hy' z' hz' => absM_div (h x' hx' y' hy' z' hz')
  have m1 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.ttu (cTT k)).mem (uev Q3ttu x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.2.2.2.2.2.1
  have m2 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.ttv (cTT k)).mem (uev Q3ttv x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.2.2.2.2.2.2.1
  have m3 : ∀ x' ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y' ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z' ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), (tEval c.ttt (cTT k)).mem (uev Q3ttt x' y' z') :=
    fun x' hx' y' hy' z' hz' => (hc.box (box_U hc hx') (box_V hc hy') (box_T hz')).2.2.2.2.2.2.2.2.1
  have hl := second_lower Q2tt Q3ttu Q3ttv Q3ttt rfl rfl rfl (bnd _ _ m1) (bnd _ _ m2) (bnd _ _ m3)
    (absM_nonneg _ (m1 x hx y hy z hz)) (absM_nonneg _ (m2 x hx y hy z hz)) (absM_nonneg _ (m3 x hx y hy z hz))
    hx hy hz
  have hcen := (hc.cen (ptZ_mem ((gq gt7 k + gq gt7 (k + 1)) / 2))).2.2
  have hcl : ((tEval c.ctt (cTTc k)).lo : ℝ) ≤
      uev Q2tt (((c.qu0 + c.qu1) / 2 : ℚ) : ℝ) (((c.qv0 + c.qv1) / 2 : ℚ) : ℝ)
        (((gq gt7 k + gq gt7 (k + 1)) / 2 : ℚ) : ℝ) * SC := lo_le hcen
  have hmv := mvT_bound (tEval c.ttu (cTT k)) (tEval c.ttv (cTT k)) (tEval c.ttt (cTT k))
    (show (chU c).mem (((c.qu1 - c.qu0) / 2 : ℚ) : ℝ) from ptZ_mem _)
    (show (chV c).mem (((c.qv1 - c.qv0) / 2 : ℚ) : ℝ) from ptZ_mem _)
    (show (chT k).mem (((gq gt7 (k + 1) - gq gt7 k) / 2 : ℚ) : ℝ) from ptZ_mem _)
  have hK : ((divUp ((c.U.mul c.V).add (cT k).neg) (cdT c k) - cpTT c k : ℤ) : ℝ) ≤ (cKT c k : ℝ) := by
    unfold cKT; push_cast; exact le_max_right _ _
  unfold cpTT at hK
  push_cast at hK hcl hmv
  have hl' := mul_le_mul_of_nonneg_right hl hSC.le
  rw [← neg_div, div_le_iff₀ hSC]
  linarith

theorem corner_sound {l : List ZI} {qa qb qt : ℚ} {md : ℕ × ℕ}
    (hl : ∀ {z : ℝ} {T : ZI}, T.mem z → (tEval l (zpw T 9)).mem (uev P7 qa qb z))
    (hn : nodeOK qa qb qt md = true) (ha : (qa : ℝ) ^ 2 < 1) (hb : (qb : ℝ) ^ 2 < 1)
    (hD : 0 < Dg qa qb qt) :
    F7 P7 qa qb qt ≤ (nodeE l qt md : ℝ) / SC := by
  have hSC := SC_pos
  have hP := le_hi (hl (ptZ_mem qt))
  have hS : 0 < (1 - (qa : ℝ) ^ 2) * (1 - (qb : ℝ) ^ 2) := mul_pos (by linarith) (by linarith)
  have hg := nodeOK_sound hn hS
  have hg2 := gLo7_le md.1 md.2
  have he := gam_eq_gamA ha hb hD
  unfold F7 nodeE
  rw [← he]
  push_cast
  rw [sub_div]
  have : uev P7 qa qb qt ≤ ((tEval l (zpw (ptZ qt) 9)).hi : ℝ) / SC := by
    rw [le_div_iff₀ hSC]; exact hP
  linarith

theorem mainChk_sound {i j k : ℕ} {c : Col7} (hc : ColV c) (hok : mainChk i j c k = true)
    {u v t : ℝ} (hu : u ∈ Icc (c.qu0 : ℝ) c.qu1) (hv : v ∈ Icc (c.qv0 : ℝ) c.qv1)
    (ht : t ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1))) :
    uev P7 u v t - gam u v t ≤ hi7 := by
  unfold mainChk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hqU, hqV, hsq, hdU, hdV, hdT, hnodes, hfin⟩ := hok
  unfold nodesOK at hnodes
  simp only [Bool.and_eq_true] at hnodes
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8⟩ := hnodes
  have hSC := SC_pos
  have hu01 : (c.qu0 : ℝ) ≤ c.qu1 := le_trans hu.1 hu.2
  have hv01 : (c.qv0 : ℝ) ≤ c.qv1 := le_trans hv.1 hv.2
  have ht01 : (gq gt7 k : ℝ) ≤ gq gt7 (k + 1) := le_trans ht.1 ht.2
  have dom : ∀ x ∈ Icc (c.qu0 : ℝ) c.qu1, ∀ y ∈ Icc (c.qv0 : ℝ) c.qv1,
      ∀ z ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)), x ^ 2 < 1 ∧ y ^ 2 < 1 ∧ 0 < Dg x y z :=
    fun x hx y hy z hz => ⟨by linarith [qU_pos hc hqU hx], by linarith [qV_pos hc hqV hy],
      (D_facts hc hsq hx hy hz).2⟩
  have m0 : ∀ {a b : ℝ}, a ≤ b → a ∈ Icc a b := fun h => left_mem_Icc.mpr h
  have m1 : ∀ {a b : ℝ}, a ≤ b → b ∈ Icc a b := fun h => right_mem_Icc.mpr h
  have corners : ∀ x ∈ ({(c.qu0 : ℝ), (c.qu1 : ℝ)} : Set ℝ), ∀ y ∈ ({(c.qv0 : ℝ), (c.qv1 : ℝ)} : Set ℝ),
      ∀ z ∈ ({(gq gt7 k : ℝ), (gq gt7 (k + 1) : ℝ)} : Set ℝ), F7 P7 x y z ≤ (cE i j c k : ℝ) / SC := by
    intro x hx y hy z hz
    have hE : ∀ (e : ℤ), e ≤ cE i j c k → (e : ℝ) / SC ≤ (cE i j c k : ℝ) / SC := fun e he =>
      div_le_div_of_nonneg_right (by exact_mod_cast he) hSC.le
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy hz
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · obtain ⟨d1, d2, d3⟩ := dom _ (m0 hu01) _ (m0 hv01) _ (m0 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).1) n1 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
    · obtain ⟨d1, d2, d3⟩ := dom _ (m0 hu01) _ (m0 hv01) _ (m1 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).1) n2 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
    · obtain ⟨d1, d2, d3⟩ := dom _ (m0 hu01) _ (m1 hv01) _ (m0 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).2.1) n3 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
    · obtain ⟨d1, d2, d3⟩ := dom _ (m0 hu01) _ (m1 hv01) _ (m1 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).2.1) n4 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
    · obtain ⟨d1, d2, d3⟩ := dom _ (m1 hu01) _ (m0 hv01) _ (m0 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).2.2.1) n5 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
    · obtain ⟨d1, d2, d3⟩ := dom _ (m1 hu01) _ (m0 hv01) _ (m1 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).2.2.1) n6 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
    · obtain ⟨d1, d2, d3⟩ := dom _ (m1 hu01) _ (m1 hv01) _ (m0 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).2.2.2) n7 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
    · obtain ⟨d1, d2, d3⟩ := dom _ (m1 hu01) _ (m1 hv01) _ (m1 ht01)
      exact le_trans (corner_sound (fun h => (hc.lines h).2.2.2) n8 d1 d2 d3)
        (hE _ (by unfold cE; simp only [le_max_iff, le_refl, true_or, or_true]))
  have kU0 : (0 : ℝ) ≤ (cKU c k : ℝ) / SC := div_nonneg (by unfold cKU; exact_mod_cast le_max_left _ _) hSC.le
  have kV0 : (0 : ℝ) ≤ (cKV c k : ℝ) / SC := div_nonneg (by unfold cKV; exact_mod_cast le_max_left _ _) hSC.le
  have kT0 : (0 : ℝ) ≤ (cKT c k : ℝ) / SC := div_nonneg (by unfold cKT; exact_mod_cast le_max_left _ _) hSC.le
  have fin : (cE i j c k : ℝ) / SC + (cKU c k : ℝ) / SC * ((c.qu1 : ℝ) - c.qu0) ^ 2 / 8 +
      (cKV c k : ℝ) / SC * ((c.qv1 : ℝ) - c.qv0) ^ 2 / 8 +
      (cKT c k : ℝ) / SC * ((gq gt7 (k + 1) : ℝ) - gq gt7 k) ^ 2 / 8 ≤ (hi7 : ℝ) := by
    have h1 : (((cE i j c k : ℚ) + ((cKU c k : ℚ) * (c.qu1 - c.qu0) ^ 2 + (cKV c k : ℚ) * (c.qv1 - c.qv0) ^ 2 +
        (cKT c k : ℚ) * (gq gt7 (k + 1) - gq gt7 k) ^ 2) / 8 : ℚ) : ℝ) ≤ ((hi7 * SC : ℚ) : ℝ) := by
      exact_mod_cast hfin
    push_cast at h1
    have h2 : ((cE i j c k : ℝ) + ((cKU c k : ℝ) * ((c.qu1 : ℝ) - c.qu0) ^ 2 +
        (cKV c k : ℝ) * ((c.qv1 : ℝ) - c.qv0) ^ 2 +
        (cKT c k : ℝ) * ((gq gt7 (k + 1) : ℝ) - gq gt7 k) ^ 2) / 8) / SC ≤ (hi7 : ℝ) := by
      rw [div_le_iff₀ hSC]; exact h1
    calc _ = ((cE i j c k : ℝ) + ((cKU c k : ℝ) * ((c.qu1 : ℝ) - c.qu0) ^ 2 +
        (cKV c k : ℝ) * ((c.qv1 : ℝ) - c.qv0) ^ 2 +
        (cKT c k : ℝ) * ((gq gt7 (k + 1) : ℝ) - gq gt7 k) ^ 2) / 8) / SC := by ring
      _ ≤ _ := h2
  have hF := cell_real P7 hu01 hv01 ht01 kU0 kV0 kT0 dom
    (fun x hx y hy z hz => KU_sound hc hqU hqV hsq hdU hx hy hz)
    (fun x hx y hy z hz => KV_sound hc hqU hqV hsq hdV hx hy hz)
    (fun x hx y hy z hz => KT_sound hc hqU hqV hsq hdT hx hy hz)
    corners fin hu hv ht
  obtain ⟨d1, d2, d3⟩ := dom u hu v hv t ht
  rw [gam_eq_gamA d1 d2 d3]
  exact hF

theorem cellChk_sound {i j k : ℕ} {c : Col7} (hc : ColV c) (hok : cellChk i j c k = true)
    {u v t : ℝ} (hu : u ∈ Icc (c.qu0 : ℝ) c.qu1) (hv : v ∈ Icc (c.qv0 : ℝ) c.qv1)
    (ht : t ∈ Icc (gq gt7 k : ℝ) (gq gt7 (k + 1)))
    (hgap : t - u * v < 778 / 1000 * √((1 - u ^ 2) * (1 - v ^ 2))) :
    uev P7 u v t - gam u v t ≤ hi7 := by
  unfold cellChk at hok
  rw [Bool.or_eq_true] at hok
  rcases hok with hs | hm
  · exfalso
    have := skipChk_sound hs (box_U hc hu) (box_V hc hv) (box_T ht)
    linarith
  · exact mainChk_sound hc hm hu hv ht

end cellproofs

end Thomson.Angle7


/-! # Degree 7, part H: covering and the final bound -/

namespace Thomson.Angle7
open Real Set Thomson.AngleCert


theorem uev_swap (P : List UMono) (u v t : ℝ) : uev (P.map swapU) u v t = uev P v u t := by
  induction P with
  | nil => rfl
  | cons m P ih =>
    rw [List.map_cons, uev_cons, uev_cons, ih]
    simp only [UMono.ev, swapU]; ring

theorem P7_symm (u v t : ℝ) : uev P7 u v t = uev P7 v u t := by
  have h1 := uev_swap P7 u v t
  have h2 : uev (P7.map swapU) u v t = uev P7 u v t := (P7_perm.map _).sum_eq
  rw [← h1, h2]

theorem gam_symm (u v t : ℝ) : gam u v t = gam v u t := by
  unfold gam; rw [mul_comm u v, mul_comm (1 - u ^ 2)]

theorem cell_pair (L : List ℚ) (n : ℕ) (hn : 0 < n) {x y : ℝ} (hxy : x ≤ y) (h0 : (gq L 0 : ℝ) ≤ x)
    (h1 : y ≤ gq L n) : ∃ i j, i ≤ j ∧ j < n ∧ ((gq L i : ℝ) ≤ x ∧ x ≤ gq L (i + 1)) ∧
      ((gq L j : ℝ) ≤ y ∧ y ≤ gq L (j + 1)) := by
  classical
  have hey : ∃ i, y ≤ (gq L (i + 1) : ℝ) := ⟨n - 1, by rw [Nat.sub_add_cancel hn]; exact h1⟩
  have hex : ∃ i, x ≤ (gq L (i + 1) : ℝ) := by
    obtain ⟨i, hi⟩ := hey; exact ⟨i, le_trans hxy hi⟩
  refine ⟨Nat.find hex, Nat.find hey, Nat.find_min' hex (le_trans hxy (Nat.find_spec hey)), ?_,
    ⟨?_, Nat.find_spec hex⟩, ⟨?_, Nat.find_spec hey⟩⟩
  · have := Nat.find_min' hey (show y ≤ (gq L (n - 1 + 1) : ℝ) by rw [Nat.sub_add_cancel hn]; exact h1)
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]; exact h0
    · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push_neg at this
      rw [Nat.sub_add_cancel h] at this; exact this.le
  · rcases Nat.eq_zero_or_pos (Nat.find hey) with h | h
    · rw [h]; linarith
    · have := Nat.find_min hey (show Nat.find hey - 1 < Nat.find hey by omega)
      push_neg at this
      rw [Nat.sub_add_cancel h] at this; exact this.le

/-- All column checks. -/
def AllCols7 : Prop := ∀ i, i < nu7 → ∀ j, j < nu7 → i ≤ j → colOK i j = true

/-- **Degree-7 angle bound** (given the column checks): on a face with edge cosines `u, v` at the
vertex, opposite edge cosine `t`, all in `[Lq, Mq]`, and face gap `> 38.9°`, the certificate
polynomial exceeds the face angle by at most `1907/10^6`. -/
theorem angle7_of_cols (hall : AllCols7) {u v t : ℝ} (hu : (Lq : ℝ) ≤ u ∧ u ≤ Mq)
    (hv : (Lq : ℝ) ≤ v ∧ v ≤ Mq) (ht : (Lq : ℝ) ≤ t ∧ t ≤ Mq)
    (hgap : t - u * v < 778 / 1000 * √((1 - u ^ 2) * (1 - v ^ 2))) :
    uev P7 u v t - gam u v t ≤ 1907 / 1000000 := by
  wlog huv : u ≤ v generalizing u v with H
  · have h := H hv hu (by rw [mul_comm v u, mul_comm (1 - v ^ 2)]; exact hgap) (le_of_lt (not_le.mp huv))
    rw [P7_symm, gam_symm]; exact h
  have g0 : (gq gu7 0 : ℝ) = Lq := by unfold gq; rw [gu7_0]
  have g1 : (gq gu7 nu7 : ℝ) = Mq := by unfold gq; rw [gu7_n]
  have g2 : (gq gt7 0 : ℝ) = Lq := by unfold gq; rw [gt7_0]
  have g3 : (gq gt7 nt7 : ℝ) = Mq := by unfold gq; rw [gt7_n]
  obtain ⟨i, j, hij, hjn, hui, hvj⟩ := cell_pair gu7 nu7 (by decide) huv (by rw [g0]; exact hu.1)
    (by rw [g1]; exact hv.2)
  obtain ⟨k, k', hkk, hk'n, htk, _⟩ := cell_pair gt7 nt7 (by decide) (le_refl t) (by rw [g2]; exact ht.1)
    (by rw [g3]; exact ht.2)
  have hkn : k < nt7 := lt_of_le_of_lt hkk hk'n
  have hcol := hall i (by omega) j hjn hij
  have hcell : cellChk i j (mkCol i j) k = true := by
    unfold colOK at hcol; rw [List.all_eq_true] at hcol; exact hcol k (List.mem_range.mpr hkn)
  have := cellChk_sound (mkCol_valid i j) hcell hui hvj htk hgap
  have e : ((hi7 : ℚ) : ℝ) = 1907 / 1000000 := by unfold hi7; norm_num
  rw [e] at this; exact this

end Thomson.Angle7


namespace Thomson.AngleCert

theorem c8_0_0 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 0 k = true := by decide +kernel
theorem c8_0_1 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 1 k = true := by decide +kernel
theorem c8_0_2 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 2 k = true := by decide +kernel
theorem c8_0_3 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 3 k = true := by decide +kernel
theorem c8_0_4 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 4 k = true := by decide +kernel
theorem c8_0_5 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 5 k = true := by decide +kernel
theorem c8_0_6 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 6 k = true := by decide +kernel
theorem c8_0_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 7 k = true := by decide +kernel
theorem c8_0_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 8 k = true := by decide +kernel
theorem c8_0_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 9 k = true := by decide +kernel
theorem c8_0_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 10 k = true := by decide +kernel
theorem c8_0_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 11 k = true := by decide +kernel
theorem c8_0_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 12 k = true := by decide +kernel
theorem c8_0_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 13 k = true := by decide +kernel
theorem c8_0_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 14 k = true := by decide +kernel
theorem c8_0_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 15 k = true := by decide +kernel
theorem c8_0_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 16 k = true := by decide +kernel
theorem c8_1_1 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 1 k = true := by decide +kernel
theorem c8_1_2 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 2 k = true := by decide +kernel
theorem c8_1_3 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 3 k = true := by decide +kernel
theorem c8_1_4 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 4 k = true := by decide +kernel
theorem c8_1_5 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 5 k = true := by decide +kernel
theorem c8_1_6 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 6 k = true := by decide +kernel
theorem c8_1_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 7 k = true := by decide +kernel
theorem c8_1_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 8 k = true := by decide +kernel
theorem c8_1_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 9 k = true := by decide +kernel
theorem c8_1_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 10 k = true := by decide +kernel
theorem c8_1_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 11 k = true := by decide +kernel
theorem c8_1_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 12 k = true := by decide +kernel
theorem c8_1_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 13 k = true := by decide +kernel
theorem c8_1_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 14 k = true := by decide +kernel
theorem c8_1_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 15 k = true := by decide +kernel
theorem c8_1_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 16 k = true := by decide +kernel
theorem c8_2_2 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 2 k = true := by decide +kernel
theorem c8_2_3 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 3 k = true := by decide +kernel
theorem c8_2_4 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 4 k = true := by decide +kernel
theorem c8_2_5 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 5 k = true := by decide +kernel
theorem c8_2_6 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 6 k = true := by decide +kernel
theorem c8_2_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 7 k = true := by decide +kernel
theorem c8_2_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 8 k = true := by decide +kernel
theorem c8_2_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 9 k = true := by decide +kernel
theorem c8_2_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 10 k = true := by decide +kernel
theorem c8_2_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 11 k = true := by decide +kernel
theorem c8_2_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 12 k = true := by decide +kernel
theorem c8_2_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 13 k = true := by decide +kernel
theorem c8_2_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 14 k = true := by decide +kernel
theorem c8_2_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 15 k = true := by decide +kernel
theorem c8_2_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 16 k = true := by decide +kernel
theorem c8_3_3 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 3 k = true := by decide +kernel
theorem c8_3_4 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 4 k = true := by decide +kernel
theorem c8_3_5 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 5 k = true := by decide +kernel
theorem c8_3_6 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 6 k = true := by decide +kernel
theorem c8_3_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 7 k = true := by decide +kernel
theorem c8_3_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 8 k = true := by decide +kernel
theorem c8_3_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 9 k = true := by decide +kernel
theorem c8_3_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 10 k = true := by decide +kernel
theorem c8_3_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 11 k = true := by decide +kernel
theorem c8_3_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 12 k = true := by decide +kernel
theorem c8_3_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 13 k = true := by decide +kernel
theorem c8_3_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 14 k = true := by decide +kernel
theorem c8_3_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 15 k = true := by decide +kernel
theorem c8_3_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 16 k = true := by decide +kernel
theorem c8_4_4 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 4 k = true := by decide +kernel
theorem c8_4_5 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 5 k = true := by decide +kernel
theorem c8_4_6 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 6 k = true := by decide +kernel
theorem c8_4_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 7 k = true := by decide +kernel
theorem c8_4_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 8 k = true := by decide +kernel
theorem c8_4_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 9 k = true := by decide +kernel
theorem c8_4_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 10 k = true := by decide +kernel
theorem c8_4_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 11 k = true := by decide +kernel
theorem c8_4_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 12 k = true := by decide +kernel
theorem c8_4_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 13 k = true := by decide +kernel
theorem c8_4_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 14 k = true := by decide +kernel
theorem c8_4_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 15 k = true := by decide +kernel
theorem c8_4_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 16 k = true := by decide +kernel
theorem c8_5_5 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 5 k = true := by decide +kernel
theorem c8_5_6 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 6 k = true := by decide +kernel
theorem c8_5_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 7 k = true := by decide +kernel
theorem c8_5_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 8 k = true := by decide +kernel
theorem c8_5_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 9 k = true := by decide +kernel
theorem c8_5_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 10 k = true := by decide +kernel
theorem c8_5_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 11 k = true := by decide +kernel
theorem c8_5_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 12 k = true := by decide +kernel
theorem c8_5_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 13 k = true := by decide +kernel
theorem c8_5_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 14 k = true := by decide +kernel
theorem c8_5_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 15 k = true := by decide +kernel
theorem c8_5_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 16 k = true := by decide +kernel
theorem c8_6_6 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 6 k = true := by decide +kernel
theorem c8_6_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 7 k = true := by decide +kernel
theorem c8_6_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 8 k = true := by decide +kernel
theorem c8_6_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 9 k = true := by decide +kernel
theorem c8_6_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 10 k = true := by decide +kernel
theorem c8_6_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 11 k = true := by decide +kernel
theorem c8_6_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 12 k = true := by decide +kernel
theorem c8_6_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 13 k = true := by decide +kernel
theorem c8_6_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 14 k = true := by decide +kernel
theorem c8_6_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 15 k = true := by decide +kernel
theorem c8_6_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 16 k = true := by decide +kernel
theorem c8_7_7 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 7 k = true := by decide +kernel
theorem c8_7_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 8 k = true := by decide +kernel
theorem c8_7_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 9 k = true := by decide +kernel
theorem c8_7_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 10 k = true := by decide +kernel
theorem c8_7_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 11 k = true := by decide +kernel
theorem c8_7_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 12 k = true := by decide +kernel
theorem c8_7_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 13 k = true := by decide +kernel
theorem c8_7_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 14 k = true := by decide +kernel
theorem c8_7_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 15 k = true := by decide +kernel
theorem c8_7_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 16 k = true := by decide +kernel
theorem c8_8_8 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 8 k = true := by decide +kernel
theorem c8_8_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 9 k = true := by decide +kernel
theorem c8_8_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 10 k = true := by decide +kernel
theorem c8_8_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 11 k = true := by decide +kernel
theorem c8_8_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 12 k = true := by decide +kernel
theorem c8_8_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 13 k = true := by decide +kernel
theorem c8_8_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 14 k = true := by decide +kernel
theorem c8_8_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 15 k = true := by decide +kernel
theorem c8_8_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 16 k = true := by decide +kernel
theorem c8_9_9 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 9 k = true := by decide +kernel
theorem c8_9_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 10 k = true := by decide +kernel
theorem c8_9_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 11 k = true := by decide +kernel
theorem c8_9_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 12 k = true := by decide +kernel
theorem c8_9_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 13 k = true := by decide +kernel
theorem c8_9_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 14 k = true := by decide +kernel
theorem c8_9_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 15 k = true := by decide +kernel
theorem c8_9_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 16 k = true := by decide +kernel
theorem c8_10_10 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 10 k = true := by decide +kernel
theorem c8_10_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 11 k = true := by decide +kernel
theorem c8_10_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 12 k = true := by decide +kernel
theorem c8_10_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 13 k = true := by decide +kernel
theorem c8_10_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 14 k = true := by decide +kernel
theorem c8_10_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 15 k = true := by decide +kernel
theorem c8_10_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 16 k = true := by decide +kernel
theorem c8_11_11 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 11 11 k = true := by decide +kernel
theorem c8_11_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 11 12 k = true := by decide +kernel
theorem c8_11_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 11 13 k = true := by decide +kernel
theorem c8_11_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 11 14 k = true := by decide +kernel
theorem c8_11_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 11 15 k = true := by decide +kernel
theorem c8_11_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 11 16 k = true := by decide +kernel
theorem c8_12_12 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 12 12 k = true := by decide +kernel
theorem c8_12_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 12 13 k = true := by decide +kernel
theorem c8_12_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 12 14 k = true := by decide +kernel
theorem c8_12_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 12 15 k = true := by decide +kernel
theorem c8_12_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 12 16 k = true := by decide +kernel
theorem c8_13_13 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 13 13 k = true := by decide +kernel
theorem c8_13_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 13 14 k = true := by decide +kernel
theorem c8_13_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 13 15 k = true := by decide +kernel
theorem c8_13_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 13 16 k = true := by decide +kernel
theorem c8_14_14 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 14 14 k = true := by decide +kernel
theorem c8_14_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 14 15 k = true := by decide +kernel
theorem c8_14_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 14 16 k = true := by decide +kernel
theorem c8_15_15 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 15 15 k = true := by decide +kernel
theorem c8_15_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 15 16 k = true := by decide +kernel
theorem c8_16_16 : ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 16 16 k = true := by decide +kernel
theorem r8_0 : ∀ j, j < 17 → 0 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 0 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_0_0
  · exact c8_0_1
  · exact c8_0_2
  · exact c8_0_3
  · exact c8_0_4
  · exact c8_0_5
  · exact c8_0_6
  · exact c8_0_7
  · exact c8_0_8
  · exact c8_0_9
  · exact c8_0_10
  · exact c8_0_11
  · exact c8_0_12
  · exact c8_0_13
  · exact c8_0_14
  · exact c8_0_15
  · exact c8_0_16

theorem r8_1 : ∀ j, j < 17 → 1 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 1 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_1_1
  · exact c8_1_2
  · exact c8_1_3
  · exact c8_1_4
  · exact c8_1_5
  · exact c8_1_6
  · exact c8_1_7
  · exact c8_1_8
  · exact c8_1_9
  · exact c8_1_10
  · exact c8_1_11
  · exact c8_1_12
  · exact c8_1_13
  · exact c8_1_14
  · exact c8_1_15
  · exact c8_1_16

theorem r8_2 : ∀ j, j < 17 → 2 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 2 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_2_2
  · exact c8_2_3
  · exact c8_2_4
  · exact c8_2_5
  · exact c8_2_6
  · exact c8_2_7
  · exact c8_2_8
  · exact c8_2_9
  · exact c8_2_10
  · exact c8_2_11
  · exact c8_2_12
  · exact c8_2_13
  · exact c8_2_14
  · exact c8_2_15
  · exact c8_2_16

theorem r8_3 : ∀ j, j < 17 → 3 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 3 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_3_3
  · exact c8_3_4
  · exact c8_3_5
  · exact c8_3_6
  · exact c8_3_7
  · exact c8_3_8
  · exact c8_3_9
  · exact c8_3_10
  · exact c8_3_11
  · exact c8_3_12
  · exact c8_3_13
  · exact c8_3_14
  · exact c8_3_15
  · exact c8_3_16

theorem r8_4 : ∀ j, j < 17 → 4 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 4 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_4_4
  · exact c8_4_5
  · exact c8_4_6
  · exact c8_4_7
  · exact c8_4_8
  · exact c8_4_9
  · exact c8_4_10
  · exact c8_4_11
  · exact c8_4_12
  · exact c8_4_13
  · exact c8_4_14
  · exact c8_4_15
  · exact c8_4_16

theorem r8_5 : ∀ j, j < 17 → 5 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 5 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_5_5
  · exact c8_5_6
  · exact c8_5_7
  · exact c8_5_8
  · exact c8_5_9
  · exact c8_5_10
  · exact c8_5_11
  · exact c8_5_12
  · exact c8_5_13
  · exact c8_5_14
  · exact c8_5_15
  · exact c8_5_16

theorem r8_6 : ∀ j, j < 17 → 6 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 6 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_6_6
  · exact c8_6_7
  · exact c8_6_8
  · exact c8_6_9
  · exact c8_6_10
  · exact c8_6_11
  · exact c8_6_12
  · exact c8_6_13
  · exact c8_6_14
  · exact c8_6_15
  · exact c8_6_16

theorem r8_7 : ∀ j, j < 17 → 7 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 7 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_7_7
  · exact c8_7_8
  · exact c8_7_9
  · exact c8_7_10
  · exact c8_7_11
  · exact c8_7_12
  · exact c8_7_13
  · exact c8_7_14
  · exact c8_7_15
  · exact c8_7_16

theorem r8_8 : ∀ j, j < 17 → 8 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 8 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_8_8
  · exact c8_8_9
  · exact c8_8_10
  · exact c8_8_11
  · exact c8_8_12
  · exact c8_8_13
  · exact c8_8_14
  · exact c8_8_15
  · exact c8_8_16

theorem r8_9 : ∀ j, j < 17 → 9 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 9 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_9_9
  · exact c8_9_10
  · exact c8_9_11
  · exact c8_9_12
  · exact c8_9_13
  · exact c8_9_14
  · exact c8_9_15
  · exact c8_9_16

theorem r8_10 : ∀ j, j < 17 → 10 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 10 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_10_10
  · exact c8_10_11
  · exact c8_10_12
  · exact c8_10_13
  · exact c8_10_14
  · exact c8_10_15
  · exact c8_10_16

theorem r8_11 : ∀ j, j < 17 → 11 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 11 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_11_11
  · exact c8_11_12
  · exact c8_11_13
  · exact c8_11_14
  · exact c8_11_15
  · exact c8_11_16

theorem r8_12 : ∀ j, j < 17 → 12 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 12 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_12_12
  · exact c8_12_13
  · exact c8_12_14
  · exact c8_12_15
  · exact c8_12_16

theorem r8_13 : ∀ j, j < 17 → 13 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 13 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_13_13
  · exact c8_13_14
  · exact c8_13_15
  · exact c8_13_16

theorem r8_14 : ∀ j, j < 17 → 14 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 14 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_14_14
  · exact c8_14_15
  · exact c8_14_16

theorem r8_15 : ∀ j, j < 17 → 15 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 15 j k = true := by
  intro j hj hij
  interval_cases j
  · exact c8_15_15
  · exact c8_15_16

theorem r8_16 : ∀ j, j < 17 → 16 ≤ j → ∀ k, k < 24 → cellOKZ ZP8 ZAA ZBB ZGG (2099 / 100000) 16 j k = true := by
  intro j hj hij
  have : j = 16 := by omega
  subst this; exact c8_16_16

theorem allCells8 : AllCells8 := by
  unfold AllCells8
  intro i hi
  interval_cases i
  · exact r8_0
  · exact r8_1
  · exact r8_2
  · exact r8_3
  · exact r8_4
  · exact r8_5
  · exact r8_6
  · exact r8_7
  · exact r8_8
  · exact r8_9
  · exact r8_10
  · exact r8_11
  · exact r8_12
  · exact r8_13
  · exact r8_14
  · exact r8_15
  · exact r8_16

end Thomson.AngleCert

namespace Thomson.Angle7

theorem col7_0_0 : colOK 0 0 = true := by decide +kernel
theorem col7_0_1 : colOK 0 1 = true := by decide +kernel
theorem col7_0_2 : colOK 0 2 = true := by decide +kernel
theorem col7_0_3 : colOK 0 3 = true := by decide +kernel
theorem col7_0_4 : colOK 0 4 = true := by decide +kernel
theorem col7_0_5 : colOK 0 5 = true := by decide +kernel
theorem col7_0_6 : colOK 0 6 = true := by decide +kernel
theorem col7_0_7 : colOK 0 7 = true := by decide +kernel
theorem col7_0_8 : colOK 0 8 = true := by decide +kernel
theorem col7_0_9 : colOK 0 9 = true := by decide +kernel
theorem col7_0_10 : colOK 0 10 = true := by decide +kernel
theorem col7_0_11 : colOK 0 11 = true := by decide +kernel
theorem col7_0_12 : colOK 0 12 = true := by decide +kernel
theorem col7_0_13 : colOK 0 13 = true := by decide +kernel
theorem col7_0_14 : colOK 0 14 = true := by decide +kernel
theorem col7_0_15 : colOK 0 15 = true := by decide +kernel
theorem col7_0_16 : colOK 0 16 = true := by decide +kernel
theorem col7_0_17 : colOK 0 17 = true := by decide +kernel
theorem col7_0_18 : colOK 0 18 = true := by decide +kernel
theorem col7_0_19 : colOK 0 19 = true := by decide +kernel
theorem col7_1_1 : colOK 1 1 = true := by decide +kernel
theorem col7_1_2 : colOK 1 2 = true := by decide +kernel
theorem col7_1_3 : colOK 1 3 = true := by decide +kernel
theorem col7_1_4 : colOK 1 4 = true := by decide +kernel
theorem col7_1_5 : colOK 1 5 = true := by decide +kernel
theorem col7_1_6 : colOK 1 6 = true := by decide +kernel
theorem col7_1_7 : colOK 1 7 = true := by decide +kernel
theorem col7_1_8 : colOK 1 8 = true := by decide +kernel
theorem col7_1_9 : colOK 1 9 = true := by decide +kernel
theorem col7_1_10 : colOK 1 10 = true := by decide +kernel
theorem col7_1_11 : colOK 1 11 = true := by decide +kernel
theorem col7_1_12 : colOK 1 12 = true := by decide +kernel
theorem col7_1_13 : colOK 1 13 = true := by decide +kernel
theorem col7_1_14 : colOK 1 14 = true := by decide +kernel
theorem col7_1_15 : colOK 1 15 = true := by decide +kernel
theorem col7_1_16 : colOK 1 16 = true := by decide +kernel
theorem col7_1_17 : colOK 1 17 = true := by decide +kernel
theorem col7_1_18 : colOK 1 18 = true := by decide +kernel
theorem col7_1_19 : colOK 1 19 = true := by decide +kernel
theorem col7_2_2 : colOK 2 2 = true := by decide +kernel
theorem col7_2_3 : colOK 2 3 = true := by decide +kernel
theorem col7_2_4 : colOK 2 4 = true := by decide +kernel
theorem col7_2_5 : colOK 2 5 = true := by decide +kernel
theorem col7_2_6 : colOK 2 6 = true := by decide +kernel
theorem col7_2_7 : colOK 2 7 = true := by decide +kernel
theorem col7_2_8 : colOK 2 8 = true := by decide +kernel
theorem col7_2_9 : colOK 2 9 = true := by decide +kernel
theorem col7_2_10 : colOK 2 10 = true := by decide +kernel
theorem col7_2_11 : colOK 2 11 = true := by decide +kernel
theorem col7_2_12 : colOK 2 12 = true := by decide +kernel
theorem col7_2_13 : colOK 2 13 = true := by decide +kernel
theorem col7_2_14 : colOK 2 14 = true := by decide +kernel
theorem col7_2_15 : colOK 2 15 = true := by decide +kernel
theorem col7_2_16 : colOK 2 16 = true := by decide +kernel
theorem col7_2_17 : colOK 2 17 = true := by decide +kernel
theorem col7_2_18 : colOK 2 18 = true := by decide +kernel
theorem col7_2_19 : colOK 2 19 = true := by decide +kernel
theorem col7_3_3 : colOK 3 3 = true := by decide +kernel
theorem col7_3_4 : colOK 3 4 = true := by decide +kernel
theorem col7_3_5 : colOK 3 5 = true := by decide +kernel
theorem col7_3_6 : colOK 3 6 = true := by decide +kernel
theorem col7_3_7 : colOK 3 7 = true := by decide +kernel
theorem col7_3_8 : colOK 3 8 = true := by decide +kernel
theorem col7_3_9 : colOK 3 9 = true := by decide +kernel
theorem col7_3_10 : colOK 3 10 = true := by decide +kernel
theorem col7_3_11 : colOK 3 11 = true := by decide +kernel
theorem col7_3_12 : colOK 3 12 = true := by decide +kernel
theorem col7_3_13 : colOK 3 13 = true := by decide +kernel
theorem col7_3_14 : colOK 3 14 = true := by decide +kernel
theorem col7_3_15 : colOK 3 15 = true := by decide +kernel
theorem col7_3_16 : colOK 3 16 = true := by decide +kernel
theorem col7_3_17 : colOK 3 17 = true := by decide +kernel
theorem col7_3_18 : colOK 3 18 = true := by decide +kernel
theorem col7_3_19 : colOK 3 19 = true := by decide +kernel
theorem col7_4_4 : colOK 4 4 = true := by decide +kernel
theorem col7_4_5 : colOK 4 5 = true := by decide +kernel
theorem col7_4_6 : colOK 4 6 = true := by decide +kernel
theorem col7_4_7 : colOK 4 7 = true := by decide +kernel
theorem col7_4_8 : colOK 4 8 = true := by decide +kernel
theorem col7_4_9 : colOK 4 9 = true := by decide +kernel
theorem col7_4_10 : colOK 4 10 = true := by decide +kernel
theorem col7_4_11 : colOK 4 11 = true := by decide +kernel
theorem col7_4_12 : colOK 4 12 = true := by decide +kernel
theorem col7_4_13 : colOK 4 13 = true := by decide +kernel
theorem col7_4_14 : colOK 4 14 = true := by decide +kernel
theorem col7_4_15 : colOK 4 15 = true := by decide +kernel
theorem col7_4_16 : colOK 4 16 = true := by decide +kernel
theorem col7_4_17 : colOK 4 17 = true := by decide +kernel
theorem col7_4_18 : colOK 4 18 = true := by decide +kernel
theorem col7_4_19 : colOK 4 19 = true := by decide +kernel
theorem col7_5_5 : colOK 5 5 = true := by decide +kernel
theorem col7_5_6 : colOK 5 6 = true := by decide +kernel
theorem col7_5_7 : colOK 5 7 = true := by decide +kernel
theorem col7_5_8 : colOK 5 8 = true := by decide +kernel
theorem col7_5_9 : colOK 5 9 = true := by decide +kernel
theorem col7_5_10 : colOK 5 10 = true := by decide +kernel
theorem col7_5_11 : colOK 5 11 = true := by decide +kernel
theorem col7_5_12 : colOK 5 12 = true := by decide +kernel
theorem col7_5_13 : colOK 5 13 = true := by decide +kernel
theorem col7_5_14 : colOK 5 14 = true := by decide +kernel
theorem col7_5_15 : colOK 5 15 = true := by decide +kernel
theorem col7_5_16 : colOK 5 16 = true := by decide +kernel
theorem col7_5_17 : colOK 5 17 = true := by decide +kernel
theorem col7_5_18 : colOK 5 18 = true := by decide +kernel
theorem col7_5_19 : colOK 5 19 = true := by decide +kernel
theorem col7_6_6 : colOK 6 6 = true := by decide +kernel
theorem col7_6_7 : colOK 6 7 = true := by decide +kernel
theorem col7_6_8 : colOK 6 8 = true := by decide +kernel
theorem col7_6_9 : colOK 6 9 = true := by decide +kernel
theorem col7_6_10 : colOK 6 10 = true := by decide +kernel
theorem col7_6_11 : colOK 6 11 = true := by decide +kernel
theorem col7_6_12 : colOK 6 12 = true := by decide +kernel
theorem col7_6_13 : colOK 6 13 = true := by decide +kernel
theorem col7_6_14 : colOK 6 14 = true := by decide +kernel
theorem col7_6_15 : colOK 6 15 = true := by decide +kernel
theorem col7_6_16 : colOK 6 16 = true := by decide +kernel
theorem col7_6_17 : colOK 6 17 = true := by decide +kernel
theorem col7_6_18 : colOK 6 18 = true := by decide +kernel
theorem col7_6_19 : colOK 6 19 = true := by decide +kernel
theorem col7_7_7 : colOK 7 7 = true := by decide +kernel
theorem col7_7_8 : colOK 7 8 = true := by decide +kernel
theorem col7_7_9 : colOK 7 9 = true := by decide +kernel
theorem col7_7_10 : colOK 7 10 = true := by decide +kernel
theorem col7_7_11 : colOK 7 11 = true := by decide +kernel
theorem col7_7_12 : colOK 7 12 = true := by decide +kernel
theorem col7_7_13 : colOK 7 13 = true := by decide +kernel
theorem col7_7_14 : colOK 7 14 = true := by decide +kernel
theorem col7_7_15 : colOK 7 15 = true := by decide +kernel
theorem col7_7_16 : colOK 7 16 = true := by decide +kernel
theorem col7_7_17 : colOK 7 17 = true := by decide +kernel
theorem col7_7_18 : colOK 7 18 = true := by decide +kernel
theorem col7_7_19 : colOK 7 19 = true := by decide +kernel
theorem col7_8_8 : colOK 8 8 = true := by decide +kernel
theorem col7_8_9 : colOK 8 9 = true := by decide +kernel
theorem col7_8_10 : colOK 8 10 = true := by decide +kernel
theorem col7_8_11 : colOK 8 11 = true := by decide +kernel
theorem col7_8_12 : colOK 8 12 = true := by decide +kernel
theorem col7_8_13 : colOK 8 13 = true := by decide +kernel
theorem col7_8_14 : colOK 8 14 = true := by decide +kernel
theorem col7_8_15 : colOK 8 15 = true := by decide +kernel
theorem col7_8_16 : colOK 8 16 = true := by decide +kernel
theorem col7_8_17 : colOK 8 17 = true := by decide +kernel
theorem col7_8_18 : colOK 8 18 = true := by decide +kernel
theorem col7_8_19 : colOK 8 19 = true := by decide +kernel
theorem col7_9_9 : colOK 9 9 = true := by decide +kernel
theorem col7_9_10 : colOK 9 10 = true := by decide +kernel
theorem col7_9_11 : colOK 9 11 = true := by decide +kernel
theorem col7_9_12 : colOK 9 12 = true := by decide +kernel
theorem col7_9_13 : colOK 9 13 = true := by decide +kernel
theorem col7_9_14 : colOK 9 14 = true := by decide +kernel
theorem col7_9_15 : colOK 9 15 = true := by decide +kernel
theorem col7_9_16 : colOK 9 16 = true := by decide +kernel
theorem col7_9_17 : colOK 9 17 = true := by decide +kernel
theorem col7_9_18 : colOK 9 18 = true := by decide +kernel
theorem col7_9_19 : colOK 9 19 = true := by decide +kernel
theorem col7_10_10 : colOK 10 10 = true := by decide +kernel
theorem col7_10_11 : colOK 10 11 = true := by decide +kernel
theorem col7_10_12 : colOK 10 12 = true := by decide +kernel
theorem col7_10_13 : colOK 10 13 = true := by decide +kernel
theorem col7_10_14 : colOK 10 14 = true := by decide +kernel
theorem col7_10_15 : colOK 10 15 = true := by decide +kernel
theorem col7_10_16 : colOK 10 16 = true := by decide +kernel
theorem col7_10_17 : colOK 10 17 = true := by decide +kernel
theorem col7_10_18 : colOK 10 18 = true := by decide +kernel
theorem col7_10_19 : colOK 10 19 = true := by decide +kernel
theorem col7_11_11 : colOK 11 11 = true := by decide +kernel
theorem col7_11_12 : colOK 11 12 = true := by decide +kernel
theorem col7_11_13 : colOK 11 13 = true := by decide +kernel
theorem col7_11_14 : colOK 11 14 = true := by decide +kernel
theorem col7_11_15 : colOK 11 15 = true := by decide +kernel
theorem col7_11_16 : colOK 11 16 = true := by decide +kernel
theorem col7_11_17 : colOK 11 17 = true := by decide +kernel
theorem col7_11_18 : colOK 11 18 = true := by decide +kernel
theorem col7_11_19 : colOK 11 19 = true := by decide +kernel
theorem col7_12_12 : colOK 12 12 = true := by decide +kernel
theorem col7_12_13 : colOK 12 13 = true := by decide +kernel
theorem col7_12_14 : colOK 12 14 = true := by decide +kernel
theorem col7_12_15 : colOK 12 15 = true := by decide +kernel
theorem col7_12_16 : colOK 12 16 = true := by decide +kernel
theorem col7_12_17 : colOK 12 17 = true := by decide +kernel
theorem col7_12_18 : colOK 12 18 = true := by decide +kernel
theorem col7_12_19 : colOK 12 19 = true := by decide +kernel
theorem col7_13_13 : colOK 13 13 = true := by decide +kernel
theorem col7_13_14 : colOK 13 14 = true := by decide +kernel
theorem col7_13_15 : colOK 13 15 = true := by decide +kernel
theorem col7_13_16 : colOK 13 16 = true := by decide +kernel
theorem col7_13_17 : colOK 13 17 = true := by decide +kernel
theorem col7_13_18 : colOK 13 18 = true := by decide +kernel
theorem col7_13_19 : colOK 13 19 = true := by decide +kernel
theorem col7_14_14 : colOK 14 14 = true := by decide +kernel
theorem col7_14_15 : colOK 14 15 = true := by decide +kernel
theorem col7_14_16 : colOK 14 16 = true := by decide +kernel
theorem col7_14_17 : colOK 14 17 = true := by decide +kernel
theorem col7_14_18 : colOK 14 18 = true := by decide +kernel
theorem col7_14_19 : colOK 14 19 = true := by decide +kernel
theorem col7_15_15 : colOK 15 15 = true := by decide +kernel
theorem col7_15_16 : colOK 15 16 = true := by decide +kernel
theorem col7_15_17 : colOK 15 17 = true := by decide +kernel
theorem col7_15_18 : colOK 15 18 = true := by decide +kernel
theorem col7_15_19 : colOK 15 19 = true := by decide +kernel
theorem col7_16_16 : colOK 16 16 = true := by decide +kernel
theorem col7_16_17 : colOK 16 17 = true := by decide +kernel
theorem col7_16_18 : colOK 16 18 = true := by decide +kernel
theorem col7_16_19 : colOK 16 19 = true := by decide +kernel
theorem col7_17_17 : colOK 17 17 = true := by decide +kernel
theorem col7_17_18 : colOK 17 18 = true := by decide +kernel
theorem col7_17_19 : colOK 17 19 = true := by decide +kernel
theorem col7_18_18 : colOK 18 18 = true := by decide +kernel
theorem col7_18_19 : colOK 18 19 = true := by decide +kernel
theorem col7_19_19 : colOK 19 19 = true := by decide +kernel
theorem cols7_0 : ∀ j, j < nu7 → 0 ≤ j → colOK 0 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_0_0
  · exact col7_0_1
  · exact col7_0_2
  · exact col7_0_3
  · exact col7_0_4
  · exact col7_0_5
  · exact col7_0_6
  · exact col7_0_7
  · exact col7_0_8
  · exact col7_0_9
  · exact col7_0_10
  · exact col7_0_11
  · exact col7_0_12
  · exact col7_0_13
  · exact col7_0_14
  · exact col7_0_15
  · exact col7_0_16
  · exact col7_0_17
  · exact col7_0_18
  · exact col7_0_19

theorem cols7_1 : ∀ j, j < nu7 → 1 ≤ j → colOK 1 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_1_1
  · exact col7_1_2
  · exact col7_1_3
  · exact col7_1_4
  · exact col7_1_5
  · exact col7_1_6
  · exact col7_1_7
  · exact col7_1_8
  · exact col7_1_9
  · exact col7_1_10
  · exact col7_1_11
  · exact col7_1_12
  · exact col7_1_13
  · exact col7_1_14
  · exact col7_1_15
  · exact col7_1_16
  · exact col7_1_17
  · exact col7_1_18
  · exact col7_1_19

theorem cols7_2 : ∀ j, j < nu7 → 2 ≤ j → colOK 2 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_2_2
  · exact col7_2_3
  · exact col7_2_4
  · exact col7_2_5
  · exact col7_2_6
  · exact col7_2_7
  · exact col7_2_8
  · exact col7_2_9
  · exact col7_2_10
  · exact col7_2_11
  · exact col7_2_12
  · exact col7_2_13
  · exact col7_2_14
  · exact col7_2_15
  · exact col7_2_16
  · exact col7_2_17
  · exact col7_2_18
  · exact col7_2_19

theorem cols7_3 : ∀ j, j < nu7 → 3 ≤ j → colOK 3 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_3_3
  · exact col7_3_4
  · exact col7_3_5
  · exact col7_3_6
  · exact col7_3_7
  · exact col7_3_8
  · exact col7_3_9
  · exact col7_3_10
  · exact col7_3_11
  · exact col7_3_12
  · exact col7_3_13
  · exact col7_3_14
  · exact col7_3_15
  · exact col7_3_16
  · exact col7_3_17
  · exact col7_3_18
  · exact col7_3_19

theorem cols7_4 : ∀ j, j < nu7 → 4 ≤ j → colOK 4 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_4_4
  · exact col7_4_5
  · exact col7_4_6
  · exact col7_4_7
  · exact col7_4_8
  · exact col7_4_9
  · exact col7_4_10
  · exact col7_4_11
  · exact col7_4_12
  · exact col7_4_13
  · exact col7_4_14
  · exact col7_4_15
  · exact col7_4_16
  · exact col7_4_17
  · exact col7_4_18
  · exact col7_4_19

theorem cols7_5 : ∀ j, j < nu7 → 5 ≤ j → colOK 5 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_5_5
  · exact col7_5_6
  · exact col7_5_7
  · exact col7_5_8
  · exact col7_5_9
  · exact col7_5_10
  · exact col7_5_11
  · exact col7_5_12
  · exact col7_5_13
  · exact col7_5_14
  · exact col7_5_15
  · exact col7_5_16
  · exact col7_5_17
  · exact col7_5_18
  · exact col7_5_19

theorem cols7_6 : ∀ j, j < nu7 → 6 ≤ j → colOK 6 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_6_6
  · exact col7_6_7
  · exact col7_6_8
  · exact col7_6_9
  · exact col7_6_10
  · exact col7_6_11
  · exact col7_6_12
  · exact col7_6_13
  · exact col7_6_14
  · exact col7_6_15
  · exact col7_6_16
  · exact col7_6_17
  · exact col7_6_18
  · exact col7_6_19

theorem cols7_7 : ∀ j, j < nu7 → 7 ≤ j → colOK 7 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_7_7
  · exact col7_7_8
  · exact col7_7_9
  · exact col7_7_10
  · exact col7_7_11
  · exact col7_7_12
  · exact col7_7_13
  · exact col7_7_14
  · exact col7_7_15
  · exact col7_7_16
  · exact col7_7_17
  · exact col7_7_18
  · exact col7_7_19

theorem cols7_8 : ∀ j, j < nu7 → 8 ≤ j → colOK 8 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_8_8
  · exact col7_8_9
  · exact col7_8_10
  · exact col7_8_11
  · exact col7_8_12
  · exact col7_8_13
  · exact col7_8_14
  · exact col7_8_15
  · exact col7_8_16
  · exact col7_8_17
  · exact col7_8_18
  · exact col7_8_19

theorem cols7_9 : ∀ j, j < nu7 → 9 ≤ j → colOK 9 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_9_9
  · exact col7_9_10
  · exact col7_9_11
  · exact col7_9_12
  · exact col7_9_13
  · exact col7_9_14
  · exact col7_9_15
  · exact col7_9_16
  · exact col7_9_17
  · exact col7_9_18
  · exact col7_9_19

theorem cols7_10 : ∀ j, j < nu7 → 10 ≤ j → colOK 10 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_10_10
  · exact col7_10_11
  · exact col7_10_12
  · exact col7_10_13
  · exact col7_10_14
  · exact col7_10_15
  · exact col7_10_16
  · exact col7_10_17
  · exact col7_10_18
  · exact col7_10_19

theorem cols7_11 : ∀ j, j < nu7 → 11 ≤ j → colOK 11 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_11_11
  · exact col7_11_12
  · exact col7_11_13
  · exact col7_11_14
  · exact col7_11_15
  · exact col7_11_16
  · exact col7_11_17
  · exact col7_11_18
  · exact col7_11_19

theorem cols7_12 : ∀ j, j < nu7 → 12 ≤ j → colOK 12 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_12_12
  · exact col7_12_13
  · exact col7_12_14
  · exact col7_12_15
  · exact col7_12_16
  · exact col7_12_17
  · exact col7_12_18
  · exact col7_12_19

theorem cols7_13 : ∀ j, j < nu7 → 13 ≤ j → colOK 13 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_13_13
  · exact col7_13_14
  · exact col7_13_15
  · exact col7_13_16
  · exact col7_13_17
  · exact col7_13_18
  · exact col7_13_19

theorem cols7_14 : ∀ j, j < nu7 → 14 ≤ j → colOK 14 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_14_14
  · exact col7_14_15
  · exact col7_14_16
  · exact col7_14_17
  · exact col7_14_18
  · exact col7_14_19

theorem cols7_15 : ∀ j, j < nu7 → 15 ≤ j → colOK 15 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_15_15
  · exact col7_15_16
  · exact col7_15_17
  · exact col7_15_18
  · exact col7_15_19

theorem cols7_16 : ∀ j, j < nu7 → 16 ≤ j → colOK 16 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_16_16
  · exact col7_16_17
  · exact col7_16_18
  · exact col7_16_19

theorem cols7_17 : ∀ j, j < nu7 → 17 ≤ j → colOK 17 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_17_17
  · exact col7_17_18
  · exact col7_17_19

theorem cols7_18 : ∀ j, j < nu7 → 18 ≤ j → colOK 18 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  interval_cases j
  · exact col7_18_18
  · exact col7_18_19

theorem cols7_19 : ∀ j, j < nu7 → 19 ≤ j → colOK 19 j = true := by
  intro j hj hij
  have hj' : j < 20 := hj
  have : j = 19 := by omega
  subst this; exact col7_19_19

theorem allCols7 : AllCols7 := by
  unfold AllCols7
  intro i hi
  have hi' : i < 20 := hi
  interval_cases i
  · exact cols7_0
  · exact cols7_1
  · exact cols7_2
  · exact cols7_3
  · exact cols7_4
  · exact cols7_5
  · exact cols7_6
  · exact cols7_7
  · exact cols7_8
  · exact cols7_9
  · exact cols7_10
  · exact cols7_11
  · exact cols7_12
  · exact cols7_13
  · exact cols7_14
  · exact cols7_15
  · exact cols7_16
  · exact cols7_17
  · exact cols7_18
  · exact cols7_19

end Thomson.Angle7


/-! # Angle rows for degrees 7 and 8 at a site

Claude, 2026-12-11. From the cell certificates (`AllCells8`, `AllCols7`) to the angle rows used by the
degree-7/8 energy certificates: at a site `i` with supporting faces `T`, the certificate polynomial
summed over the faces is at most `2π + |T|·hi`. -/

namespace Thomson.AngleRows
open Real Set Thomson.AngleCert Thomson.Angle7

/-! ## Degree 8: the trigonometric certificate polynomial in dot-product form -/

/-- `Σ c u^a1 v^a2 (t - u v)^a3` for the monomials of a trigonometric certificate polynomial. -/
noncomputable def pev (P : List Mono) (u v t : ℝ) : ℝ :=
  (P.map (fun m => (m.c : ℝ) * u ^ m.a1 * v ^ m.a2 * (t - u * v) ^ m.a3)).sum

def shapeOK (P : List Mono) : Bool := P.all (fun m => m.b1 == m.a3 && m.b2 == m.a3 && m.b3 == 0)

theorem tev_eq_pev (P : List Mono) (h : shapeOK P = true) (a b g : ℝ) :
    tev P a b g = pev P (cos a) (cos b) (cos a * cos b + cos g * sin a * sin b) := by
  induction P with
  | nil => simp [tev, pev]
  | cons m P ih =>
    have hm := List.all_eq_true.mp h m (by simp)
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨⟨h1, h2⟩, h3⟩ := hm
    have hP : shapeOK P = true := List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (by simp [hx]))
    have ih' := ih hP
    simp only [tev, pev, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih']
    congr 1
    simp only [Mono.ev]
    rw [h1, h2, h3]
    have e : cos a * cos b + cos g * sin a * sin b - cos a * cos b = cos g * sin a * sin b := by ring
    rw [e]
    ring

theorem shape_P8 : shapeOK P8 = true := by decide +kernel

theorem cos_deg55 : (Mq : ℝ) ≤ cos (deg 55) := by
  have h := (tb_mem 55 (by norm_num)).1.1
  have hc : ((Mq * SC : ℚ) : ℝ) ≤ (((tb 55).c.lo : ℤ) : ℚ) := by exact_mod_cast (by decide +kernel :
    (Mq * SC : ℚ) ≤ (((tb 55).c.lo : ℤ) : ℚ))
  have hS := SC_pos
  push_cast at hc
  unfold deg
  nlinarith

theorem cos_deg106 : cos (deg 106) ≤ (Lq : ℝ) := by
  have h := (tb_mem 106 (by norm_num)).1.2
  have hc : ((((tb 106).c.hi : ℤ) : ℚ) : ℝ) ≤ ((Lq * SC : ℚ) : ℝ) := by exact_mod_cast (by decide +kernel :
    (((tb 106).c.hi : ℤ) : ℚ) ≤ Lq * SC)
  have hS := SC_pos
  push_cast at hc
  unfold deg
  nlinarith

theorem cos_deg36 : (778 / 1000 : ℝ) ≤ cos (deg 36) := by
  have h := (tb_mem 36 (by norm_num)).1.1
  have hc : (((778 / 1000 : ℚ) * SC : ℚ) : ℝ) ≤ (((tb 36).c.lo : ℤ) : ℚ) := by exact_mod_cast (by decide +kernel :
    ((778 / 1000 : ℚ) * SC : ℚ) ≤ (((tb 36).c.lo : ℤ) : ℚ))
  have hS := SC_pos
  push_cast at hc
  unfold deg
  nlinarith

theorem deg_le_pi {m : ℕ} (hm : m ≤ 180) : deg m ≤ π := by
  unfold deg
  have : (m : ℝ) ≤ 180 := by exact_mod_cast hm
  rw [div_le_iff₀ (by norm_num)]; nlinarith [Real.pi_pos]

theorem deg_nonneg' (m : ℕ) : 0 ≤ deg m := by unfold deg; positivity

/-- Common facts about the face cosine `C = (t - uv)/√((1-u²)(1-v²))`. -/
theorem face_cos {u v t : ℝ} (hu : u ^ 2 < 1) (hv : v ^ 2 < 1) (hG : 0 ≤ Dg u v t) :
    -1 ≤ (t - u * v) / √((1 - u ^ 2) * (1 - v ^ 2)) ∧ (t - u * v) / √((1 - u ^ 2) * (1 - v ^ 2)) ≤ 1 ∧
      (t - u * v) / √((1 - u ^ 2) * (1 - v ^ 2)) * (√(1 - u ^ 2) * √(1 - v ^ 2)) = t - u * v := by
  have hq : 0 < (1 - u ^ 2) * (1 - v ^ 2) := mul_pos (by linarith) (by linarith)
  have hS : 0 < √((1 - u ^ 2) * (1 - v ^ 2)) := Real.sqrt_pos.mpr hq
  have hS2 : √((1 - u ^ 2) * (1 - v ^ 2)) ^ 2 = (1 - u ^ 2) * (1 - v ^ 2) := Real.sq_sqrt hq.le
  have hsplit : √(1 - u ^ 2) * √(1 - v ^ 2) = √((1 - u ^ 2) * (1 - v ^ 2)) :=
    (Real.sqrt_mul (by linarith) _).symm
  have hsq : (t - u * v) ^ 2 ≤ √((1 - u ^ 2) * (1 - v ^ 2)) ^ 2 := by
    rw [hS2]; have := hG; unfold Dg at this; nlinarith
  have hab := abs_le_of_sq_le_sq' hsq hS.le
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hS]; linarith [hab.1]
  · rw [div_le_iff₀ hS]; linarith [hab.2]
  · rw [hsplit]; field_simp

/-- **Degree-8 face bound** in dot-product form. -/
theorem face8 (hall : AllCells8) {u v t : ℝ} (hu : (Lq : ℝ) ≤ u ∧ u ≤ Mq) (hv : (Lq : ℝ) ≤ v ∧ v ≤ Mq)
    (ht : (Lq : ℝ) ≤ t ∧ t ≤ Mq) (hgap : t - u * v < 778 / 1000 * √((1 - u ^ 2) * (1 - v ^ 2)))
    (hG : 0 ≤ Dg u v t) : pev P8 u v t - gam u v t ≤ 2099 / 100000 := by
  have hL : (Lq : ℝ) = -2258 / 10000 := by unfold Lq; norm_num
  have hM : (Mq : ℝ) = 283449 / 500000 := by unfold Mq; norm_num
  have hu2 : u ^ 2 < 1 := by nlinarith [hu.1, hu.2]
  have hv2 : v ^ 2 < 1 := by nlinarith [hv.1, hv.2]
  have hu1 : -1 ≤ u ∧ u ≤ 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hv1 : -1 ≤ v ∧ v ≤ 1 := ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨hC1, hC2, hCS⟩ := face_cos hu2 hv2 hG
  set C := (t - u * v) / √((1 - u ^ 2) * (1 - v ^ 2)) with hCdef
  have ha : cos (arccos u) = u := Real.cos_arccos hu1.1 hu1.2
  have hb : cos (arccos v) = v := Real.cos_arccos hv1.1 hv1.2
  have hc : cos (gam u v t) = C := Real.cos_arccos hC1 hC2
  have hsa : sin (arccos u) = √(1 - u ^ 2) := Real.sin_arccos u
  have hsb : sin (arccos v) = √(1 - v ^ 2) := Real.sin_arccos v
  have htt : cos (arccos u) * cos (arccos v) + cos (gam u v t) * sin (arccos u) * sin (arccos v) = t := by
    rw [ha, hb, hc, hsa, hsb, mul_assoc C, hCS]; ring
  -- angle ranges
  have hpi := Real.pi_pos
  have a55 : ∀ {x : ℝ}, -1 ≤ x → x ≤ Mq → deg 55 ≤ arccos x := fun h1 h2 => by
    have := Real.antitone_arccos (le_trans h2 cos_deg55)
    rwa [Real.arccos_cos (deg_nonneg' 55) (deg_le_pi (by norm_num))] at this
  have a106 : ∀ {x : ℝ}, (Lq : ℝ) ≤ x → arccos x ≤ deg 106 := fun h1 => by
    have := Real.antitone_arccos (le_trans cos_deg106 h1)
    rwa [Real.arccos_cos (deg_nonneg' 106) (deg_le_pi (by norm_num))] at this
  have hC778 : C < 778 / 1000 := by
    have hS : 0 < √((1 - u ^ 2) * (1 - v ^ 2)) := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
    rw [hCdef, div_lt_iff₀ hS]; linarith
  have g36 : deg 36 ≤ gam u v t := by
    have := Real.antitone_arccos (le_trans hC778.le cos_deg36)
    rwa [Real.arccos_cos (deg_nonneg' 36) (deg_le_pi (by norm_num))] at this
  have g180 : gam u v t ≤ deg 180 := by
    have : deg 180 = π := by unfold deg; push_cast; ring
    rw [this]; exact Real.arccos_le_pi _
  have h := angle8_of_cells hall ⟨a55 hu1.1 hu.2, a106 hu.1⟩ ⟨a55 hv1.1 hv.2, a106 hv.1⟩ ⟨g36, g180⟩
    (by rw [htt]; exact ht)
  unfold Fval at h
  rw [tev_eq_pev P8 shape_P8, htt, ha, hb] at h
  exact h

/-! ## From sites and faces to the dot-product form -/

open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang
open Thomson.Frame3D Thomson.AngleArc Thomson.Sectors Thomson.Degree9Const Thomson.Degree9

theorem gam_eq_arccos_cosGap {p : Configuration 11} {i a b : Fin 11}
    (hu : 0 < 1 - dot (p i) (p a) ^ 2) :
    gam (dot (p i) (p a)) (dot (p i) (p b)) (dot (p a) (p b)) = Real.arccos (cosGap p i a b) := by
  unfold gam cosGap
  rw [Real.sqrt_mul hu.le]

/-- Bounds for one supporting face through site `i`. -/
theorem face_data {p : Configuration 11} (hs : OnUnitSphere p) {fs : List ThreePhysicalGraphs.Face}
    (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ 283449/500000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103/2) (i : Fin 11)
    {g : ThreePhysicalGraphs.Face} (hg : g ∈ fs) (hgi : hasVertex g i = true) :
    let a := (others g i).1
    let b := (others g i).2
    ((Lq : ℝ) ≤ dot (p i) (p a) ∧ dot (p i) (p a) ≤ Mq) ∧ ((Lq : ℝ) ≤ dot (p i) (p b) ∧ dot (p i) (p b) ≤ Mq) ∧
    ((Lq : ℝ) ≤ dot (p a) (p b) ∧ dot (p a) (p b) ≤ Mq) ∧
    dot (p a) (p b) - dot (p i) (p a) * dot (p i) (p b) <
      778 / 1000 * √((1 - dot (p i) (p a) ^ 2) * (1 - dot (p i) (p b) ^ 2)) ∧
    0 ≤ Dg (dot (p i) (p a)) (dot (p i) (p b)) (dot (p a) (p b)) ∧
    gam (dot (p i) (p a)) (dot (p i) (p b)) (dot (p a) (p b)) = Real.arccos (cosGap p i a b) := by
  intro a b
  have hmemF : ∀ g ∈ fs, faceToFinset g ∈ listToTriangulation fs := fun g hg =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hcorner : g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2 :=
    corners_of_card3 (ht.2.all_triangles _ (hmemF g hg))
  have hrg : Rot g i a b := by
    refine rot_others g i ?_
    simp only [hasVertex, Bool.or_eq_true, beq_iff_eq] at hgi
    tauto
  obtain ⟨hia, hib, hab⟩ := rot_distinct hrg hcorner
  obtain ⟨n, hn, hσ0, hna, hnb, hup⟩ := support_rot hrg (hm.supports g hg)
  have hc : (6222/10000 : ℝ) ≤ Real.cos (r * π / 180) := cos_radius_ge hr.1 hR
  have hσ : (6222/10000 : ℝ) ≤ dot n (p i) := le_trans hc (Thomson.DegreeHigh.height_ge hr hn hup)
  have hua := Thomson.DegreeHigh.plane_pair_dot hs hn (rfl : dot n (p i) = dot n (p i)) hna
  have hub := Thomson.DegreeHigh.plane_pair_dot hs hn (rfl : dot n (p i) = dot n (p i)) hnb
  have hab' := Thomson.DegreeHigh.plane_pair_dot hs hn hna hnb
  have hσ2 : (6222/10000 : ℝ) ^ 2 ≤ dot n (p i) ^ 2 := by nlinarith
  have hu0 : -2258/10000 ≤ dot (p i) (p a) := by nlinarith
  have hv0 : -2258/10000 ≤ dot (p i) (p b) := by nlinarith
  have hw0 : -2258/10000 ≤ dot (p a) (p b) := by nlinarith
  have hu1 := hcap i _ hia
  have hv1 := hcap i _ hib
  have hw1 := hcap _ _ hab
  have hid := gram_height (p i) (p a) (p b) n (unit_dot hs i) (unit_dot hs _) (unit_dot hs _) hn hna hnb
  have hG := gram_nonneg (p i) (p a) (p b) (unit_dot hs i) (unit_dot hs _) (unit_dot hs _)
  have hdu : 0 < 1 - dot (p i) (p a) ^ 2 := by nlinarith
  have hL : (Lq : ℝ) = -2258 / 10000 := by unfold Lq; norm_num
  have hM : (Mq : ℝ) = 283449 / 500000 := by unfold Mq; norm_num
  refine ⟨⟨by rw [hL]; exact hu0, by rw [hM]; exact hu1⟩, ⟨by rw [hL]; exact hv0, by rw [hM]; exact hv1⟩,
    ⟨by rw [hL]; exact hw0, by rw [hM]; exact hw1⟩,
    face_gap_poly _ _ _ _ hu0 hu1 hv0 hv1 hw1 hσ hid hG, ?_, gam_eq_arccos_cosGap hdu⟩
  unfold Dg; nlinarith [hG]

/-! ## The angle rows -/

/-- **Degree-7 angle row** (given the column checks). -/
theorem angle_row7 (hall : AllCols7) {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ 283449/500000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103/2) (i : Fin 11) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      uev P7 (dot (p i) (p (others g i).1)) (dot (p i) (p (others g i).2))
        (dot (p (others g i).1) (p (others g i).2)) ≤
      2 * π + ((fs.filter (fun g => hasVertex g i)).toFinset.card : ℝ) * (1907 / 1000000) := by
  have hlt : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) < 1 := fun j k h => by linarith [hcap j k h]
  have hmemF : ∀ g ∈ fs, faceToFinset g ∈ listToTriangulation fs := fun g hg =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2 := fun g hg =>
    corners_of_card3 (ht.2.all_triangles _ (hmemF g hg))
  have hsum := angle_sum_le hs hm hlt hcorner i
  have each : ∀ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      uev P7 (dot (p i) (p (others g i).1)) (dot (p i) (p (others g i).2))
        (dot (p (others g i).1) (p (others g i).2)) ≤
      Real.arccos (cosGap p i (others g i).1 (others g i).2) + 1907 / 1000000 := by
    intro g hg
    rw [List.mem_toFinset, List.mem_filter] at hg
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := face_data hs hm ht hcap hr hR i hg.1 hg.2
    have := angle7_of_cols hall h1 h2 h3 h4
    rw [h6] at this; linarith
  have h1 := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  linarith

/-- **Degree-8 angle row** (given the cell checks). -/
theorem angle_row8 (hall : AllCells8) {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ 283449/500000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103/2) (i : Fin 11) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      pev P8 (dot (p i) (p (others g i).1)) (dot (p i) (p (others g i).2))
        (dot (p (others g i).1) (p (others g i).2)) ≤
      2 * π + ((fs.filter (fun g => hasVertex g i)).toFinset.card : ℝ) * (2099 / 100000) := by
  have hlt : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) < 1 := fun j k h => by linarith [hcap j k h]
  have hmemF : ∀ g ∈ fs, faceToFinset g ∈ listToTriangulation fs := fun g hg =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hcorner : ∀ g ∈ fs, g.1 ≠ g.2.1 ∧ g.2.1 ≠ g.2.2 ∧ g.1 ≠ g.2.2 := fun g hg =>
    corners_of_card3 (ht.2.all_triangles _ (hmemF g hg))
  have hsum := angle_sum_le hs hm hlt hcorner i
  have each : ∀ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      pev P8 (dot (p i) (p (others g i).1)) (dot (p i) (p (others g i).2))
        (dot (p (others g i).1) (p (others g i).2)) ≤
      Real.arccos (cosGap p i (others g i).1 (others g i).2) + 2099 / 100000 := by
    intro g hg
    rw [List.mem_toFinset, List.mem_filter] at hg
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := face_data hs hm ht hcap hr hR i hg.1 hg.2
    have := face8 hall h1 h2 h3 h4 h5
    rw [h6] at this; linarith
  have h1 := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
  linarith

end Thomson.AngleRows


namespace Thomson.AngleRows
open Real Set Thomson.AngleCert Thomson.Angle7
open Thomson.DelaunayHandoff ThreePhysicalGraphs BoundaryRegistration CatalogDegreeTable SphereTriang
open Thomson.Frame3D Thomson.AngleArc Thomson.Sectors Thomson.Degree9Const Thomson.Degree9

/-- **Degree-7 angle row.** -/
theorem angle_row7_final {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ 283449/500000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103/2) (i : Fin 11) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      uev P7 (dot (p i) (p (others g i).1)) (dot (p i) (p (others g i).2))
        (dot (p (others g i).1) (p (others g i).2)) ≤
      2 * π + ((fs.filter (fun g => hasVertex g i)).toFinset.card : ℝ) * (1907 / 1000000) :=
  angle_row7 allCols7 hs hm ht hcap hr hR i

/-- **Degree-8 angle row.** -/
theorem angle_row8_final {p : Configuration 11} (hs : OnUnitSphere p)
    {fs : List ThreePhysicalGraphs.Face} (hm : BoundaryMesh p fs) (ht : Triangulates p fs)
    (hcap : ∀ j k : Fin 11, j ≠ k → dot (p j) (p k) ≤ 283449/500000)
    {r : ℝ} (hr : CoveringRadius.HasRadius p r) (hR : r < 103/2) (i : Fin 11) :
    ∑ g ∈ (fs.filter (fun g => hasVertex g i)).toFinset,
      pev P8 (dot (p i) (p (others g i).1)) (dot (p i) (p (others g i).2))
        (dot (p (others g i).1) (p (others g i).2)) ≤
      2 * π + ((fs.filter (fun g => hasVertex g i)).toFinset.card : ℝ) * (2099 / 100000) :=
  angle_row8 allCells8 hs hm ht hcap hr hR i

end Thomson.AngleRows

#print axioms Thomson.AngleRows.angle_row7_final
#print axioms Thomson.AngleRows.angle_row8_final
#print axioms Thomson.Degree9.degree_le_eight
