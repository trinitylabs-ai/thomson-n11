import SidePlaneArc
namespace Thomson.DelaunayHandoff.ShellPhysical.Domain
open Transfer
noncomputable section
set_option maxHeartbeats 1800000

theorem tiny_angles {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/256) :
    |Real.cos x - (1-x^2/2)| ≤ x^2/1000000 ∧
    |Real.sinc x - (1-x^2/6)| ≤ x^2/4000 := by
  have h : |x| ≤ 1 := by rw [abs_of_nonneg hx];linarith
  have cc := Real.cos_bound h
  have ss := Real.sin_bound h
  rw [abs_of_nonneg hx] at cc ss
  constructor
  · refine cc.trans ?_
    have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hu 2) (sq_nonneg x)
    linarith only [hb,sq_nonneg x]
  rcases hx.eq_or_lt with hz|hz
  · rw [← hz];norm_num
  apply le_of_mul_le_mul_left _ hz
  rw [← abs_of_nonneg hx,←abs_mul,abs_of_nonneg hx,mul_sub,angle_sinc]
  rw [show x * (1-x^2/6) = x - x^3/6 by ring]
  exact ss.trans (by linarith only [mul_le_mul_of_nonneg_left hu (pow_nonneg hx 3),pow_nonneg hx 3])

theorem sinc_double (x : ℝ) :
    Real.sinc (2*x) = Real.sinc x * Real.cos x := by
  by_cases h : x = 0
  · simp [h]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) h)
  rw [angle_sinc,Real.sin_two_mul, ← angle_sinc x]
  ring

end
end Thomson.DelaunayHandoff.ShellPhysical.Domain
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.tiny_angles
#print axioms Thomson.DelaunayHandoff.ShellPhysical.Domain.sinc_double
