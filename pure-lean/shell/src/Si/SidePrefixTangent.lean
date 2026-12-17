import SideMid

namespace Thomson.Frame33.Collar
open SideMid
noncomputable section
set_option maxHeartbeats 5300000
set_option maxRecDepth 11000
set_option Elab.async false

theorem sin_small_lo {s : ℝ} (h : 0 ≤ s) : s-s^3/6 ≤ Real.sin s := by
  rcases h.eq_or_lt with z|z
  · rw [← z]; norm_num
  have h' := sinc_floor z.le
  rw [Real.sinc_of_ne_zero z.ne',le_div_iff₀ z] at h'
  linarith only [h']

private theorem double_cos (u : ℝ) :
    Real.cos (2*u) = 1 - 2*(Real.sin u)^2 := by
  rw [Real.cos_two_mul]
  linarith only [Real.sin_sq_add_cos_sq u]

theorem upper_cos (x : ℝ) : Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  have h {u : ℝ} (hu : 0 ≤ u) :
      Real.cos (2*u) ≤ 1-(2*u)^2/2+(2*u)^4/24 := by
    rcases le_total (u^2) 6 with v|v
    · have hz : 0 ≤ u-u^3/6 := by linarith only [mul_le_mul_of_nonneg_left v hu]
      rw [double_cos]
      linarith only [pow_le_pow_left₀ hz (sin_small_lo hu) 2, pow_nonneg hu 6]
    · linarith only [Real.cos_le_one (2*u),mul_le_mul_of_nonneg_left v (sq_nonneg u),
        show 6 ≤ u^2 from v]
  have k := h (div_nonneg (abs_nonneg x) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.cos_abs,sq_abs,
    show |x|^4 = x^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at k
  exact k

theorem sin_small_hi {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u-u^3/6+u^5/120 := by
  let f := fun v : ℝ => v-v^3/6+v^5/120-Real.sin v
  have hd : ∀ v, HasDerivAt f (1-v^2/2+v^4/24-Real.cos v) v := by
    intro v
    unfold f
    convert (((hasDerivAt_id' v).sub (((hasDerivAt_id' v).pow 3).div_const 6)).add
        (((hasDerivAt_id' v).pow 5).div_const 120)).sub (Real.hasDerivAt_sin v)
      using 1 <;> norm_num <;> ring
  have hm : Monotone f :=
    monotone_of_hasDerivAt_nonneg hd (fun v => sub_nonneg.mpr (upper_cos v))
  have hl := hm hu
  norm_num [f] at hl
  linarith only [hl]

theorem upper_sinc {u : ℝ} (hu : 0 ≤ u) :
    Real.sinc u ≤ 1-u^2/6+u^4/120 := by
  rcases hu.eq_or_lt with z|z
  · rw [← z]; norm_num
  rw [Real.sinc_of_ne_zero z.ne', div_le_iff₀ z]
  linarith only [sin_small_hi hu]

theorem lower_cos {u : ℝ} (h : 0 ≤ u) (hb : u^2 ≤ (74/100:ℝ)^2) :
    1-u^2/2+817*u^4/20000 ≤ Real.cos u := by
  let v := u/2
  have hv : 0 ≤ v := by unfold v; positivity
  have hs : v^2 ≤ (37/100:ℝ)^2 := by unfold v; linarith only [hb]
  have hn : 0 ≤ Real.sin v := by
    linarith only [sin_small_lo hv, mul_le_mul_of_nonneg_left hs hv,hv]
  have he := pow_le_pow_left₀ hn (sin_small_hi hv) 2
  have ht : v^4 ≤ ((37/100:ℝ)^2)^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg v) hs 2
  rw [show u = 2*v by unfold v; ring, double_cos]
  linarith only [he, mul_le_mul_of_nonneg_right hs (pow_nonneg hv 4),
    mul_le_mul_of_nonneg_right ht (pow_nonneg hv 6), pow_nonneg hv 8, pow_nonneg hv 4]

theorem projection_minorant {t a b c w : ℝ}
    (ht : 0 ≤ t) (h2 : t^2 ≤ (74/100:ℝ)^2)
    (ha : 0 ≤ a) (hb : -w ≤ b) (hw : 0 ≤ w)
    (hc : c ≤ 817*a/20000-w/120) :
    a*(1-t^2/2)+b*(1-t^2/6)+c*t^4 ≤ a * Real.cos t + b * Real.sinc t := by
  have h1 := mul_le_mul_of_nonneg_left (lower_cos ht h2) ha
  have h3 := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr (sinc_floor ht))
  have h4 := mul_le_mul_of_nonneg_left (upper_sinc ht) hw
  linarith only [h1,h3,h4,mul_le_mul_of_nonneg_right hc (pow_nonneg ht 4)]

theorem tangent_minorant {t a b c w : ℝ}
    (ht : 0 ≤ t) (h2 : t^2 ≤ (74/100:ℝ)^2)
    (ha : 0 ≤ a) (hb : -w ≤ b) (hw : 0 ≤ w)
    (hc : c ≤ 817*a/20000-w/120) (hp : 0 < c) (d : ℝ) :
    a + b + (d-a/2)*t^2 - (b+6*d)^2/(144*c) ≤
      a*Real.cos t + b*Real.sinc t := by
  refine le_trans ?_ (projection_minorant ht h2 ha hb hw hc)
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity : (0:ℝ) < 144*c)]
  linarith only [sq_nonneg (12*c*t^2-b-6*d)]

end
end Thomson.Frame33.Collar
#print axioms Thomson.Frame33.Collar.tangent_minorant
