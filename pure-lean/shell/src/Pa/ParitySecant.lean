import EarlyJetBlossom
import Mathlib.Tactic.LinearCombination

/-! A single annulus as one ball test. The subtraction has only degrees
two and four. It dominates the constant debit for every r in [a,b]. -/
namespace Thomson.EarlyJet.Solo
open Blossom
noncomputable section
set_option maxHeartbeats 1800000

def charge (a b d t : ℝ) : ℝ := d*((1/a^2+1/b^2)*t-1/a^2*t^2)

theorem plenty {a b d r : ℝ} (ha : 0 < a) (hr : a ≤ r) (hb : r ≤ b) (hd : 0 ≤ d) :
    d ≤ b^2 * charge a b d ((r/b)^2) := by
  have h1 := ha.trans_le hr
  have h2 := h1.trans_le hb
  have h : b^2 * charge a b d ((r/b)^2) - d =
      d * ((r^2-a^2)*(b^2-r^2))/(a^2*b^2) := by
    unfold charge
    field_simp
    ring
  apply sub_nonneg.mp
  rw [h]
  exact div_nonneg (mul_nonneg hd (mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hr _))
    (sub_nonneg.mpr (pow_le_pow_left₀ h1.le hb _)))) (by positivity)

def poly (c : Series) (b : ℝ) : ℝ := normalized c b
def amp (c : Series) (s : ℝ) : Series := fun k => s^k*c k

theorem convert {c : Series} {r b : ℝ} (hb : 0 < b) :
    b^2 * poly (amp c (r/b)) b = r^2 * normalized c r := by
  unfold poly normalized amp
  field_simp

theorem paid {c : Series} {a b d r : ℝ} (ha : 0 < a) (hr : a ≤ r) (hb : r ≤ b)
    (hd : 0 ≤ d) (h : charge a b d ((r/b)^2) < poly (amp c (r/b)) b) :
    d < r^2 * normalized c r := by
  have hp := (ha.trans_le hr).trans_le hb
  rw [← convert hp]
  exact lt_of_le_of_lt (plenty ha hr hb hd) (mul_lt_mul_of_pos_left h (by positivity))

theorem from_gram {a b D r q V L M ε : ℝ} (ha : 0 < a) (hr : a ≤ r) (hb : r ≤ b)
    (hd : 0 ≤ D) (hq : q = (r/b)^2) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (he : 0 < ε)
    (hp : charge a b D q + ε*q + (L + (1-q)*M) ≤ V) : D < b^2 * V := by
  have hp' := (ha.trans_le hr).trans_le hb
  subst q
  have ht := (ha.trans_le hr)
  refine lt_of_le_of_lt (plenty ha hr hb hd) (mul_lt_mul_of_pos_left ?_ (by positivity))
  have hv : 0 ≤ L + (1-(r/b)^2)*M := add_nonneg hl (mul_nonneg (sub_nonneg.mpr
    (pow_le_one₀ (div_nonneg ht.le hp'.le) ((div_le_one hp').mpr hb))) hm)
  exact lt_of_lt_of_le ((lt_add_of_pos_right _ (mul_pos he (sq_pos_of_pos
    (div_pos ht hp')))).trans_le (le_add_of_nonneg_right hv)) hp

end
end Thomson.EarlyJet.Solo
#print axioms Thomson.EarlyJet.Solo.paid
