import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Geodesic constraint from DERIVATION.md §2. -/
namespace Thomson.R731

set_option maxHeartbeats 800000

private theorem cos_sqrt_upper (q : ℝ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    Real.cos (Real.sqrt q) ≤ 1 - q/2 + q^2/24 - q^3/720 + q^4/40320 := by
  let f : ℕ → ℝ := fun n => q^n / (Nat.factorial (2*n) : ℝ)
  have hdec : Antitone f := by
    intro m n hmn
    exact div_le_div₀ (pow_nonneg hq m) (pow_le_pow_of_le_one hq hu hmn)
      (by exact_mod_cast Nat.factorial_pos (2*m))
      (by exact_mod_cast Nat.factorial_le (Nat.mul_le_mul_left 2 hmn))
  have hsum : HasSum (fun n => (-1)^n * f n) (Real.cos (Real.sqrt q)) := by
    simpa only [f, pow_mul, Real.sq_sqrt hq, mul_div_assoc] using
      Real.hasSum_cos (Real.sqrt q)
  refine (hdec.tendsto_le_alternating_series hsum.tendsto_sum_nat 2).trans ?_
  norm_num [Finset.sum_range_succ, f, Nat.factorial]

/-- At a site whose squared chord is at most 0.523, the cubic polynomial
bounds the squared angle. We work with q itself in the Taylor estimate. -/
theorem angle_sq_le (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 523/1000) :
    (Real.arccos (1-z/2))^2 ≤ z+z^2/12+z^3/80 := by
  let q := z+z^2/12+z^3/80
  have hq : 0 ≤ q := by unfold q; positivity
  have hq1 : q ≤ 1 := by
    unfold q
    linarith only [hu, pow_le_pow_left₀ hz hu 2, pow_le_pow_left₀ hz hu 3]
  -- The square and cube bounds keep the polynomial comparison at degree four.
  have hl : z^2/12 ≤ q-z := by
    unfold q
    linarith only [pow_nonneg hz 3]
  have hd : 0 ≤ q-z := le_trans (by positivity) hl
  have hb : q-z ≤ 9/100*z^2 := by
    unfold q
    linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg z), sq_nonneg z]
  have hsq : q^2 ≤ z^2 + z^3/6 + z^4/30 := by
    have h := pow_le_pow_left₀ hd hb 2
    unfold q at h ⊢
    linarith only [h, pow_nonneg hz 4]
  have hcube : z^3+z^4/4 ≤ q^3 := by
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg z),
      mul_nonneg (sq_nonneg (q-z)) (show 0 ≤ q+2*z by positivity)]
  have hcos : Real.cos (Real.sqrt q) ≤ 1-z/2 := by
    have h4 := pow_le_pow_of_le_one hq hq1 (show 3 ≤ (4:ℕ) by decide)
    have h3 := mul_le_mul_of_nonneg_right hu (pow_nonneg hz 3)
    have eq : q = z+z^2/12+z^3/80 := rfl
    linarith only [cos_sqrt_upper q hq hq1, eq, hsq, hcube, h4, h3, pow_nonneg hz 3]
  have hpi : Real.sqrt q ≤ Real.pi := by
    have h := Real.sqrt_le_sqrt hq1
    rw [Real.sqrt_one] at h
    linarith only [h, Real.two_le_pi]
  have hang := Real.arccos_le_arccos hcos
  rw [Real.arccos_cos (Real.sqrt_nonneg q) hpi] at hang
  exact (pow_le_pow_left₀ (Real.arccos_nonneg _) hang 2).trans_eq (Real.sq_sqrt hq)

/-- Linear upper bound for q on [0,b], anchored at the two endpoints. -/
private theorem sum_cubic_le {ι : Type*} (S : Finset ι) (z : ι → ℝ) (b w : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hb : 0 ≤ b) (hc : ∀ i ∈ S, z i ≤ b)
    (hs : ∑ i ∈ S, z i ≤ w) :
    ∑ i ∈ S, (z i+(z i)^2/12+(z i)^3/80) ≤ w*(1+b/12+b^2/80) := by
  calc
    _ ≤ ∑ i ∈ S, z i*(1+b/12+b^2/80) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hc i hi
      linarith only [mul_le_mul_of_nonneg_left h (hz i),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hz i) h 2) (hz i)]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hs (by positivity)

private theorem two_site_le (m h a : ℝ) (hm : 0 ≤ m) (ha : m/2 ≤ a) (hh : a ≤ h) :
    (a+a^2/12+a^3/80)+((m-a)+(m-a)^2/12+(m-a)^3/80) ≤
    (h+h^2/12+h^3/80)+((m-h)+(m-h)^2/12+(m-h)^3/80) := by
  have h1 : 0 ≤ h-a := sub_nonneg.mpr hh
  have h2 : 0 ≤ h+a-m := by linarith only [ha,hh]
  linarith only [mul_nonneg (mul_nonneg h1 h2)
    (show (0:ℝ) ≤ 1/6+3*m/80 by positivity)]

/-- The extremal split places h at one site and m-h at a second site. -/
theorem majorize_sq_chords {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (h m : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hcap : ∀ i, z i ≤ h)
    (hs : ∑ i, z i ≤ m) (hm : h ≤ m) (hm2 : m ≤ 2*h) :
    ∑ i, (z i+(z i)^2/12+(z i)^3/80) ≤
      (h+h^2/12+h^3/80)+((m-h)+(m-h)^2/12+(m-h)^3/80) := by
  classical
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
  have hm0 : 0 ≤ m := (hz a).trans ((hcap a).trans hm)
  rcases le_total (z a) (m/2) with hsmall | hlarge
  · refine (sum_cubic_le Finset.univ z (m/2) m hz (by positivity)
      (fun i hi => (hmax i hi).trans hsmall) hs).trans ?_
    refine le_trans (le_of_eq ?_) (two_site_le m h (m/2) hm0 le_rfl (by linarith only [hm2]))
    ring
  · rw [← Finset.add_sum_erase _ _ ha] at hs ⊢
    have hb := (hcap a).trans hm
    have hrest : ∑ i ∈ Finset.univ.erase a, z i ≤ m-z a := by linarith only [hs]
    have hc : ∀ i ∈ Finset.univ.erase a, z i ≤ m-z a := fun i hi =>
      (Finset.single_le_sum (fun j _ => hz j) hi).trans hrest
    refine (add_le_add_right (sum_cubic_le _ z (m-z a) (m-z a) hz
      (sub_nonneg.mpr hb) hc hrest) _).trans ?_
    refine le_trans (le_of_eq ?_) (two_site_le m h (z a) hm0 hlarge (hcap a))
    ring

/-- Geodesic lower bound on total squared chord in the root-radius test. -/
theorem geo_bound (z : Fin 11 → ℝ) (d h m : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hcap : ∀ i, z i ≤ h) (hs : ∑ i, z i = d)
    (hh : h ≤ 523/1000) (hm : h ≤ m) (hm2 : m ≤ 2*h)
    (hr : ((1170599/1600000:ℝ)-7/10^15)^2 ≤ ∑ i, (Real.arccos (1-z i/2))^2)
    (hq : (h+h^2/12+h^3/80)+((m-h)+(m-h)^2/12+(m-h)^3/80) <
      ((1170599/1600000:ℝ)-7/10^15)^2) : m ≤ d := by
  by_contra! hdm
  have h1 := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => angle_sq_le (z i) (hz i) ((hcap i).trans hh))
  have h2 := majorize_sq_chords z h m hz hcap (hs.trans_le hdm.le) hm hm2
  exact hq.not_ge (hr.trans (h1.trans h2))

end Thomson.R731

#print axioms Thomson.R731.angle_sq_le
#print axioms Thomson.R731.majorize_sq_chords
#print axioms Thomson.R731.geo_bound
#check Thomson.R731.geo_bound
