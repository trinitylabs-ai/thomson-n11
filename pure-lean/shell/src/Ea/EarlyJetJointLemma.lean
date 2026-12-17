import EarlyJetJointPower
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1100000

theorem sym2 (g : List ℕ) (u : Dir) :
    power2 (exact2 g) u = B2 (fetch g) u / (R:ℝ)^2 + power2 R2 u/2 := by
  simp only [power2,exact2,B2,add_mul,sum_add_distrib,div_mul_eq_mul_div,mul_assoc,←sumFrac]
theorem sym3 (g : List ℕ) (u : Dir) :
    power3 (exact3 g) u = 2 * B3 (fetch g) u / (R:ℝ)^2 + Collar.H * power3 R3 u := by
  simp only [power3,exact3,B3,add_mul,sum_add_distrib,div_mul_eq_mul_div,mul_assoc,←sumFrac,←mul_sum]

theorem dead_sum {u : Dir} (hu : (∑ i, u i ^ 2) = 1) :
    power2 (fun p q => (dead p q:ℝ)) u = 1 := by
  simp [power2,dead,ite_mul,←sq,hu]

theorem sym4 (g : List ℕ) {u : Dir} (hu : (∑ i, u i ^ 2) = 1) :
    power4 (exact4 g) u =
      2*(B4 (fetch g) u / (R:ℝ)^2 + power2 R2 u/2 - 2/10^4) := by
  have h p q r s : exact4 g p q r s * (u p * u q * u r * u s) =
      2*((fetch g (idx p q) (idx r s):ℝ) * (u p * u q * u r * u s) / (R:ℝ)^2) +
      (R2 p q * (u p*u q)/2 - 2/10^4*((dead p q:ℝ)*(u p*u q))) *
        ((dead r s:ℝ)*(u r*u s)) +
      ((dead p q:ℝ)*(u p*u q)) *
        (R2 r s * (u r*u s)/2 - 2/10^4*((dead r s:ℝ)*(u r*u s))) := by unfold exact4;ring
  have h₀ := dead_sum hu
  unfold power2 at h₀
  simp only [power4,h,B4,sum_add_distrib,←sumFrac,←mul_sum,←sum_mul,h₀,mul_one,sum_sub_distrib,power2]
  ring

variable {u : Dir} {g : List ℕ} {t : ℝ}

theorem combineErr (hu : (∑ p, u p ^ 2) = 1) (ht : 0 ≤ t) (hb : t ≤ 1)
    (h2 : ok2 g) (h3 : ∀ p, ok3 g p) (h4 : ∀ p q, ok4 g p q) :
    -(2/10^6) ≤ eval (fetch g) u t / (R:ℝ)^2 +
      (power2 R2 u/2 + t*Collar.H*power3 R3 u + t^2*(power2 R2 u/2-2/10^4)) := by
  have h₂ := low₂ hu h2
  have h₃ := low₃ hu h3
  have h₄ := low₄ hu h4
  rw [sym2] at h₂
  rw [sym3] at h₃
  rw [sym4 _ hu] at h₄
  have h₁ := pow_le_pow_left₀ ht hb 2
  have h₅ := mul_le_mul_of_nonneg_left h₃ ht
  have h₆ := mul_le_mul_of_nonneg_left h₄ (sq_nonneg t)
  unfold eval
  norm_num [R] at h₂ h₅ h₆ ⊢
  linarith only [h₂,h₅,h₆,h₁,hb]

end
end Thomson.EarlyJet.Kro.Joint.Bank
