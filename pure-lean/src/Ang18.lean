import Ang18Int
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Q72 cosine and angle comparisons with integer witnesses. The initial
angle k / 2^53 has a fourth-order error of at most k^4 / 2^212. Each
doubling starts on [0,π/2], including the one producing a negative cosine. -/
namespace Thomson.Graph18
open Real
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

namespace AngInt

theorem positiveS : (0:ℝ) < S := by norm_num [S]

theorem floor_mul (m : ℤ) {d : ℤ} (hd : d ≠ 0) :
    ((m / d : ℤ):ℝ) * d ≤ m := by
  have h : ((m / d * d : ℤ):ℝ) ≤ m := by exact_mod_cast Int.ediv_mul_le m hd
  rwa [Int.cast_mul] at h

theorem ceil_mul (m : ℤ) {d : ℤ} (hd : d ≠ 0) :
    (m:ℝ) ≤ ((-((-m) / d) : ℤ):ℝ) * d := by
  have h := floor_mul (-m) hd
  rw [Int.cast_neg] at h
  rw [Int.cast_neg, neg_mul]
  exact le_neg.mp h

theorem start_bounds {k : ℕ} (hk : k ≤ 3216) :
    (seed k : ℝ) ≤ cos ((k:ℝ) / 2^53) * S ∧
    cos ((k:ℝ) / 2^53) * S ≤ (seed k : ℝ) + (k:ℝ)^4 := by
  let x := (k:ℝ) / 2^53
  have hx : 0 ≤ x := by unfold x; positivity
  have hx1 : |x| ≤ 1 := by
    have hb : (k:ℝ) ≤ 3216 := by exact_mod_cast hk
    rw [abs_of_nonneg hx]
    unfold x
    linarith only [hb]
  have hu := (abs_le.mp (Real.cos_bound hx1)).2
  rw [abs_of_nonneg hx] at hu
  have htop : cos x ≤ 1 - x^2/2 + x^4 := by
    linarith only [hu,pow_nonneg hx 4]
  have he : (seed k:ℝ) = (1-x^2/2)*S := by
    unfold seed x S
    push_cast
    ring
  have h4 : x^4 * S = (k:ℝ)^4 := by
    unfold x S
    push_cast
    ring
  rw [he,← h4,← add_mul]
  exact ⟨mul_le_mul_of_nonneg_right Real.one_sub_sq_div_two_le_cos positiveS.le,
    mul_le_mul_of_nonneg_right htop positiveS.le⟩

theorem step {x : ℝ} {l u : ℤ} (hc : 0 ≤ cos x)
    (hl : (l:ℝ) ≤ cos x * S) (hu : cos x * S ≤ (u:ℝ)) :
    (((2*(max 0 l)^2)/S-S : ℤ):ℝ) ≤ cos (2*x) * S ∧
    cos (2*x) * S ≤ ((-((-(2*u^2))/S)-S : ℤ):ℝ) := by
  have h0 := mul_nonneg hc positiveS.le
  have hm : ((max 0 l:ℤ):ℝ) ≤ cos x * S := by
    rcases le_total 0 l with h|h
    · rw [max_eq_right h]; exact hl
    · rw [max_eq_left h, Int.cast_zero]; exact h0
  have hm0 : (0:ℝ) ≤ ((max 0 l:ℤ):ℝ) := by exact_mod_cast (le_max_left (0:ℤ) l)
  have hlow := pow_le_pow_left₀ hm0 hm 2
  have hupp := pow_le_pow_left₀ h0 hu 2
  have hf := floor_mul (2*(max 0 l)^2) (show S ≠ 0 by norm_num [S])
  have hg := ceil_mul (2*u^2) (show S ≠ 0 by norm_num [S])
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at hf hg
  rw [Real.cos_two_mul, Int.cast_sub, Int.cast_sub]
  constructor
  · apply le_of_mul_le_mul_right _ positiveS
    linarith only [hf,hlow]
  · apply le_of_mul_le_mul_right _ positiveS
    linarith only [hg,hupp]

theorem rad_le {k : ℕ} (hk : k ≤ 3216) : (k:ℝ) / 1024 ≤ π := by
  have hb : (k:ℝ) ≤ 3216 := by exact_mod_cast hk
  linarith only [hb,Real.pi_gt_d4]

theorem scaled {k : ℕ} (hk : k ≤ 3216) (n : ℕ) (hn : n ≤ 43) :
    (lower k n:ℝ) ≤ cos ((k:ℝ) / 2^53 * 2^n) * S ∧
    cos ((k:ℝ) / 2^53 * 2^n) * S ≤ (upper k n:ℝ) := by
  induction n with
  | zero =>
    simpa only [lower,upper,pow_zero,mul_one,Int.cast_add,Int.cast_pow,Int.cast_natCast]
      using start_bounds hk
  | succ n ih =>
    have hi := ih (Nat.le_of_succ_le hn)
    have hpow : (2:ℝ)^n ≤ 2^42 :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le_succ hn)
    have harg : (k:ℝ) / 2^53 * 2^n ≤ π/2 := by
      have hh := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (k:ℝ) / 2^53 by positivity)
      linarith only [hh,rad_le hk]
    have hneg : -(π/2) ≤ (k:ℝ) / 2^53 * 2^n :=
      (neg_nonpos.mpr (by positivity)).trans (by positivity)
    rw [lower,upper,show (k:ℝ)/2^53 * 2^(n+1) = 2*((k:ℝ)/2^53 * 2^n) by ring]
    exact step (Real.cos_nonneg_of_neg_pi_div_two_le_of_le hneg harg) hi.1 hi.2

end AngInt

open AngInt

theorem cos_bounds {k : ℕ} (hk : k ≤ 3216) :
    (cosLo k : ℝ) / 2^72 ≤ cos ((k:ℝ)/1024) ∧ cos ((k:ℝ)/1024) ≤ (cosHi k:ℝ) / 2^72 := by
  have hs := scaled hk 43 (le_refl _)
  rw [show (k:ℝ)/2^53 * 2^43 = (k:ℝ)/1024 by ring] at hs
  have hl := (floor_mul (lower k 43) (show (2:ℤ)^140 ≠ 0 by norm_num)).trans hs.1
  have hu := hs.2.trans (ceil_mul (upper k 43) (show (2:ℤ)^140 ≠ 0 by norm_num))
  rw [← cosLo] at hl
  rw [← cosHi] at hu
  simp only [S,Int.cast_pow,Int.cast_ofNat] at hl hu
  constructor
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
    linarith only [hl]
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^72)).mpr
    linarith only [hu]

theorem angle_lower {k : ℕ} (hk : k ≤ 3216) {z : ℝ} (h : z ≤ (cosLo k:ℝ) / 2^72) :
    (k:ℝ)/1024 ≤ Real.arccos z := by
  have hh := Real.arccos_le_arccos (h.trans (cos_bounds hk).1)
  rwa [Real.arccos_cos (x := (k:ℝ)/1024) (by positivity) (rad_le hk)] at hh

theorem angle_upper {k : ℕ} (hk : k ≤ 3216) {z : ℝ} (h : (cosHi k:ℝ) / 2^72 ≤ z) :
    Real.arccos z ≤ (k:ℝ)/1024 := by
  have hh := Real.arccos_le_arccos ((cos_bounds hk).2.trans h)
  rwa [Real.arccos_cos (x := (k:ℝ)/1024) (by positivity) (rad_le hk)] at hh

end Thomson.Graph18

#print axioms Thomson.Graph18.cos_bounds
#print axioms Thomson.Graph18.angle_lower
#print axioms Thomson.Graph18.angle_upper
