import EarlyJetJointLemma
import EarlyJetJointSwap
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 1350000
set_option maxRecDepth 6000

/-- Global lift reconstruction. The certified scalar norm pays for the
approximation of q2, q3, the 550 rewritten squares, and every coefficient
of the remaining second-, third-, and fourth-order comparison. -/
theorem budget (a : S → S → Hints) (b : S → S → List ℕ) (f : List (ℕ × ℕ))
    {g : List ℕ} (hv : valid (aux a b data ++ bonus f)) (hc : Complete (aux a b data ++ bonus f) 0 g)
    (h2 : ok2 g) (h3 : ∀ p, ok3 g p) (h4 : ∀ p q, check4 g p q = true)
    {u : Dir} (hu : (∑ i, u i ^ 2) = 1) {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1)
    {x y z : ℝ}
    (hx : power2 R2 u - 55*(1/10^14) ≤ x)
    (hy : power3 R3 u - 55*(1/10^14) ≤ y)
    (hz : total (values a b u) - 55*(3/10^8) ≤ Collar.H^2*z) :
    -(2/10^5) ≤ Collar.score x y z t := by
  have h₁ := combineErr hu ht hb h2 h3 (fun p q => recover4 hc p q (h4 p q))
  have h₂ := credit a b f u t hv hc
  have h₃ := mul_le_mul_of_nonneg_left hx (sq_nonneg t)
  have h₄ := mul_le_mul_of_nonneg_left hy (mul_nonneg ht Collar.Hpos.le)
  have h₅ := mul_le_mul_of_nonneg_left hz (sq_nonneg t)
  have h₆ := pow_le_pow_left₀ ht hb 2
  unfold Collar.score
  have h₇ : t*Collar.H ≤ 1 := mul_le_one₀ hb Collar.Hpos.le (by norm_num [Collar.H])
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hx]
end
end Thomson.EarlyJet.Kro.Joint.Bank
