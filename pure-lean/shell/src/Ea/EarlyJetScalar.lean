import EarlyJetEighth
import EarlyJetPrizes

/-! A uniform radius and speed price, valid for any cutoff n≥8. -/
namespace Thomson.EarlyJet
open Finset
noncomputable section

def hi : ℝ := 220000000001/10^12
def rateHi : ℝ := 141422/100000
def frameHi : ℝ := 1 + 74/10^15
def unitFee (n : ℕ) : ℝ :=
  allPrices n * rateHi^(n-8) * hi^(n-2) / n.factorial
def fee (n : ℕ) : ℝ := unitFee n * (20 * frameHi^4)

theorem unitFee_nonneg (n : ℕ) : 0 ≤ unitFee n := by
  unfold unitFee allPrices rateHi hi
  positivity

theorem term_price {a r p : ℝ} {n : ℕ} (hn : 8 ≤ n)
    (hp : 0 ≤ p) (hpr : p ≤ rateHi) (hr : 0 ≤ r) (hh : r ≤ hi)
    (h : a ≤ allPrices n) :
    a * maj (p*r) n ≤ (unitFee n * r^2) * p^8 := by
  have hpw : p^n ≤ rateHi^(n-8)*p^8 := by
    calc
      _ = p^(n-8)*p^8 := by rw [← pow_add, Nat.sub_add_cancel hn]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hpr _) (pow_nonneg hp _)
  have hrw : r^n ≤ hi^(n-2)*r^2 := by
    calc
      _ = r^(n-2)*r^2 := by rw [← pow_add, Nat.sub_add_cancel (show 2≤n by omega)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hh _) (sq_nonneg _)
  unfold unitFee maj
  rw [mul_pow]
  have hprod := mul_le_mul hpw hrw (pow_nonneg hr _)
    ((pow_nonneg hp _).trans hpw)
  have hfrac := div_le_div_of_nonneg_right hprod (Nat.cast_nonneg n.factorial)
  refine le_trans (mul_le_mul h hfrac (by positivity) (by unfold allPrices; positivity)) ?_
  exact le_of_eq (by ring)

theorem accumulate (f g : Fin 11 → Fin 11 → ℝ) (s : Fin 11 → ℝ)
    (hs : (∑ i, s i ^ 2) ≤ frameHi) (r : ℝ) (n : ℕ)
    (h : ∀ i j, i < j → f i j - unitFee n * r^2 * (s i + s j)^8 ≤ g i j) :
    edges univ f - fee n * r^2 ≤ edges univ g := by
  let q : Fin 11 → Fin 11 → ℝ := fun i j => (s i + s j)^8
  have h8 : edges univ q ≤ 20 * frameHi^4 :=
    (eighth_eleven s).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hs 4) (by norm_num))
  have hprice : unitFee n * r^2 * edges univ q ≤ fee n * r^2 := by
    refine (mul_le_mul_of_nonneg_left h8 (mul_nonneg (unitFee_nonneg n) (sq_nonneg _))).trans ?_
    exact le_of_eq (by unfold fee; ring)
  refine (sub_le_sub_left hprice _).trans ?_
  unfold edges
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos hij,if_pos hij,if_pos hij]
    exact h i j hij
  · simp only [if_neg hij, mul_zero, sub_zero, le_refl]

theorem cost9 : fee 9 ≤ 94/10^6 := by
  norm_num [fee, unitFee, rateHi, hi, frameHi, allPrices, Nat.factorial]
theorem cost10 : fee 10 ≤ 871/10^8 := by
  norm_num [fee, unitFee, rateHi, hi, frameHi, allPrices, Nat.factorial]
theorem cost11 : fee 11 ≤ 735/10^9 := by
  norm_num [fee, unitFee, rateHi, hi, frameHi, allPrices, Nat.factorial]
theorem cost15 : fee 15 ≤ 169/10^13 := by
  norm_num [fee, unitFee, rateHi, hi, frameHi, allPrices, Nat.factorial]

end
end Thomson.EarlyJet
