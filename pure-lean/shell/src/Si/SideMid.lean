import SideLive

namespace Thomson.Frame33.SideMid
open Real
noncomputable section
set_option maxHeartbeats 4100000
set_option maxRecDepth 11000

theorem sinc_floor {t : ℝ} (ht : 0 ≤ t) : 1-t^2/6 ≤ Real.sinc t := by
  rcases ht.eq_or_lt with rfl|ht
  · norm_num
  let f := fun x : ℝ => Real.sin x - x + x^3/6
  have hf : ∀ x, HasDerivAt f (Real.cos x - 1 + x^2/2) x := by
    intro x
    unfold f
    convert ((Real.hasDerivAt_sin x).sub (hasDerivAt_id' x)).add
      (((hasDerivAt_id' x).pow 3).div_const 6) using 1 <;> norm_num <;> ring
  have hmono : Monotone f := monotone_of_hasDerivAt_nonneg hf (by
    intro x
    change (0:ℝ) ≤ Real.cos x - 1 + x^2/2
    linarith only [Real.one_sub_sq_div_two_le_cos (x:=x)])
  have h := hmono ht.le
  simp only [f,Real.sin_zero,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div] at h
  rw [Real.sinc_of_ne_zero ht.ne',le_div_iff₀ ht]
  linarith only [h]

theorem local_bound (a b x y h k d : ℝ) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hv : x^2+y^2 ≤ (74/100:ℝ)^2)
    (hn : (a^2+b^2)*(74/100:ℝ)^2 ≤ d^2)
    (hk : h/2+d/6 ≤ k) :
    h + (a*x+b*y) - k*(x^2+y^2) ≤
      h*Real.cos (Real.sqrt (x^2+y^2)) + (a*x+b*y)*Real.sinc (Real.sqrt (x^2+y^2)) := by
  let t := Real.sqrt (x^2+y^2)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have hl : a*x+b*y ≤ d := by
    apply le_of_sq_le_sq _ hd
    have hs := (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ a^2+b^2)).trans hn
    linarith only [hs,sq_nonneg (a*y-b*x)]
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=t)) hh
  have he := mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (Real.sinc_le_one t))
  have hu := mul_le_mul_of_nonneg_left (sinc_floor ht) hd
  have hw := mul_le_mul_of_nonneg_right hk (sq_nonneg t)
  rw [ht2] at hc hu hw
  change _ ≤ h*Real.cos t + (a*x+b*y)*Real.sinc t
  linarith only [hc,he,hu,hw]

theorem norm_row (a b : ℝ) :
    let t := Real.sqrt (a^2+b^2)
    Real.cos t ^2 + (a*Real.sinc t)^2 + (b*Real.sinc t)^2 = 1 := by
  intro t
  have h : t*Real.sinc t = Real.sin t := by
    by_cases e : t=0
    · rw [e]; simp
    rw [Real.sinc_of_ne_zero e,mul_div_cancel₀ _ e]
  have hs := Real.sin_sq_add_cos_sq t
  rw [← h,mul_pow,show t^2 = a^2+b^2 from Real.sq_sqrt (by positivity)] at hs
  linarith only [hs]

theorem norm_sum (c s a b p q t u : ℝ) (hc : s^2 = 1-c^2)
    (h1 : a^2 + b^2 + p^2 = 1) (h2 : q^2+t^2+u^2 = 1)
    (hcap : c*a*q + s*(b*q + a*t) + (p*u-c*b*t) ≤ 5668513/10000000) :
    (a+c*q+s*t)^2 + (b+s*q-c*t)^2 + (p+u)^2 ≤ 2+2*(5668513/10000000:ℝ) := by
  linarith only [hcap,h1,h2,congrArg (fun w => w*(q^2+t^2)) hc]

theorem support (a b c p q t k : ℝ)
    (hm : a^2+b^2+c^2 ≤ 2+2*(5668513/10000000:ℝ))
    (hk : (565/1000:ℝ)^2*(2+2*(5668513/10000000:ℝ)) + p^2+q^2+t^2 ≤
          2*(565/1000:ℝ)*k) : p*a+q*b+t*c ≤ k := by
  linarith only [hm,hk,sq_nonneg (565/1000*a-p),sq_nonneg (565/1000*b-q),sq_nonneg (565/1000*c-t)]

end
end Thomson.Frame33.SideMid
#print axioms Thomson.Frame33.SideMid.sinc_floor
#print axioms Thomson.Frame33.SideMid.local_bound
#print axioms Thomson.Frame33.SideMid.norm_row
#print axioms Thomson.Frame33.SideMid.norm_sum
#print axioms Thomson.Frame33.SideMid.support
