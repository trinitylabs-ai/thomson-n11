import Box18

/-! Integer bounds for the numerator and the squared denominator in the
projected cosine formula. Only the two radial intervals must be interior. -/
namespace Thomson.Graph18

def num (a c d e f : ℤ) : ℤ := a*2^72 - Box18.prodHi c d e f 1 1

def rlo (a b : ℤ) : ℤ := (2^72)^2 - max (a^2) (b^2)

def rhi (a b : ℤ) : ℤ := (2^72)^2 - Box18.near a b ^ 2

private theorem sqUpper {a b : ℤ} {x : ℝ} (h : (a : ℝ) ≤ x ∧ x ≤ b) :
    x^2 ≤ ((max (a^2) (b^2) : ℤ) : ℝ) := by
  push_cast
  rcases le_total 0 x with hp | hn
  · exact le_max_of_le_right (pow_le_pow_left₀ hp h.2 2)
  · apply le_max_of_le_left
    simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr hn) (neg_le_neg h.1) 2

private theorem radius {a b : ℤ} {x : ℝ}
    (h : (a : ℝ) ≤ x*2^72 ∧ x*2^72 ≤ b) (ha : 0 < rlo a b) :
    0 < 1-x^2 ∧ (rlo a b : ℝ) ≤ (1-x^2)*(2^72)^2 ∧
      (1-x^2)*(2^72)^2 ≤ (rhi a b : ℝ) := by
  have E : (1-x^2)*(2^72)^2 = (2^72)^2 - (x*2^72)^2 := by ring
  have hl : (rlo a b : ℝ) ≤ (1-x^2)*(2^72)^2 := by
    rw [E, rlo, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat]
    exact sub_le_sub (le_refl _) (sqUpper h)
  have hu : (1-x^2)*(2^72)^2 ≤ (rhi a b : ℝ) := by
    rw [E, rhi, Int.cast_sub, Int.cast_pow, Int.cast_pow, Int.cast_ofNat, Int.cast_pow]
    exact sub_le_sub (le_refl _) (Box18.sqBound h)
  have hp : 0 < (rlo a b : ℝ) := by exact_mod_cast ha
  exact ⟨pos_of_mul_pos_left (hp.trans_le hl) (by positivity), hl, hu⟩

theorem dot_bounds {a b c d e f : ℤ} {x y z : ℝ}
    (hx : (a : ℝ) ≤ x*2^72 ∧ x*2^72 ≤ b)
    (hy : (c : ℝ) ≤ y*2^72 ∧ y*2^72 ≤ d)
    (hz : (e : ℝ) ≤ z*2^72 ∧ z*2^72 ≤ f)
    (hc : 0 < rlo c d) (he : 0 < rlo e f) :
    let r := Real.sqrt (1-y^2) * Real.sqrt (1-z^2)
    0 < r ∧ (num a c d e f : ℝ) ≤ (x-y*z)*(2^72)^2 ∧
      ((rlo c d * rlo e f : ℤ) : ℝ) ≤ r^2*(2^72)^4 ∧
      r^2*(2^72)^4 ≤ ((rhi c d * rhi e f : ℤ) : ℝ) := by
  obtain ⟨py,ly,uy⟩ := radius hy hc
  obtain ⟨pz,lz,uz⟩ := radius hz he
  have hp : 0 < (rlo c d : ℝ) := by exact_mod_cast hc
  have hq : 0 < (rlo e f : ℝ) := by exact_mod_cast he
  have hnum : (num a c d e f : ℝ) ≤ (x-y*z)*(2^72)^2 := by
    have ht := Box18.prodBound hy hz
      (show ((1 : ℤ) : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ (1 : ℤ) by norm_num)
    rw [num, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rw [show (x-y*z)*(2^72)^2 = x*2^72*2^72 - y*2^72*(z*2^72)*1 by ring]
    exact sub_le_sub (mul_le_mul_of_nonneg_right hx.1 (by positivity)) ht
  refine ⟨mul_pos (Real.sqrt_pos.2 py) (Real.sqrt_pos.2 pz), hnum, ?_⟩
  rw [mul_pow, Real.sq_sqrt py.le, Real.sq_sqrt pz.le, Int.cast_mul, Int.cast_mul]
  rw [show (1-y^2)*(1-z^2)*(2^72)^4 =
    ((1-y^2)*(2^72)^2)*((1-z^2)*(2^72)^2) by ring]
  exact ⟨mul_le_mul ly lz hq.le (hp.le.trans ly),
    mul_le_mul uy uz (hq.le.trans lz) ((hp.le.trans ly).trans uy)⟩

end Thomson.Graph18

#print axioms Thomson.Graph18.dot_bounds
