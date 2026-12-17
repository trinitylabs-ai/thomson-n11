import EarlyJetWeights
namespace Thomson.EarlyJet.Packed
open Finset Packet
noncomputable section
set_option maxHeartbeats 800000

theorem wpos (p : C) : 0 < w p := div_pos (w_pos p) wPos

theorem paid3 (p q r : C) :
    R3 p q r ^ 2 ≤ (fee p q r:ℝ) / m * Z3 p q r := by
  have hp := w_pos p
  have hq := w_pos q
  have hr := w_pos r
  have hm := mPos
  have hs := sPos
  have ho := wPos
  have he := ceilVal (z:=2*Ω^2*m*Q3 p q r ^ 2)
    (d:=(6 * scale^5)^2 * weight p * (weight q + weight r))
    (by push_cast; positivity)
  rw [fee,entryTax]
  push_cast at he ⊢
  unfold R3 Z3 w
  field_simp at he ⊢
  linarith only [he]

theorem quad_sq {a b z : ℝ} (hz : 0 < z) (h : a^2 ≤ b*z) (t L c : ℝ) :
    -(b*L^2 + z*(c*t)^2) ≤ 2*c*L*(a*t) := by
  apply le_of_mul_le_mul_right _ hz
  linarith only [sq_nonneg (a*L+z*c*t),mul_le_mul_of_nonneg_right h (sq_nonneg L)]

theorem factor3 {u : Dir} (hu : (∑ i, u i ^ 2) = 1) :
    (∑ p, ∑ q, ∑ r, Z3 p q r * (19*(u p*u q*u r))^2) = 361*(W u)^2 := by
  have step (p q r : C) : Z3 p q r * (19*(u p*u q*u r))^2 =
      361/2 * (w p*u p^2 * (w q*u q^2) * (u r^2) +
          w p*u p^2 * (u q^2) * (w r*u r^2)) := by unfold Z3; ring
  simp only [step,← mul_sum,sum_add_distrib,hu,mul_one]
  unfold W
  simp only [← sum_mul,← mul_sum,hu,one_mul]
  ring

theorem estimate3 (h : Register) (h3 : ∀ p : C, ∃ l, Licensed p l)
    {u : Dir} (hu : (∑ i, u i ^ 2) = 1) :
    -(19 * W u) ≤ ∑ p, ∑ q, ∑ r, R3 p q r * (u p*u q*u r) := by
  have ht : (∑ p, ∑ q, ∑ r, (fee p q r:ℝ)) ≤ 361*(m:ℝ) := by exact_mod_cast price3 h h3
  have hh : (∑ p, ∑ q, ∑ r, (fee p q r:ℝ) / m) ≤ 361 := by
    simp only [← sumFrac]
    exact (div_le_iff₀ mPos).mpr ht
  have item (p q r : C) := quad_sq (by
      change 0 < w p * (w q + w r)/2
      exact div_pos (mul_pos (wpos p) (add_pos (wpos q) (wpos r))) (by norm_num))
    (paid3 p q r) (u p*u q*u r) (W u) 19
  have total := sum_le_sum (s:=univ) (fun p _ => sum_le_sum (s:=univ) (fun q _ =>
    sum_le_sum (s:=univ) (fun r _ => item p q r)))
  simp only [sum_neg_distrib,sum_add_distrib,← mul_sum] at total
  rw [factor3 hu] at total
  have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg (W u))
  simp only [sum_mul] at hh'
  have hp : 0 < W u := lt_of_lt_of_le (by norm_num : (0:ℝ) < 39/1000) (min_W hu)
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh',total]

end
end Thomson.EarlyJet.Packed
