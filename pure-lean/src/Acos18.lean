import Acos18Int
import Ang18

namespace Thomson.Graph18
set_option maxRecDepth 4000
set_option maxHeartbeats 500000

/-- For a nonnegative cosine, the upper denominator bound gives the
larger required numerator. For a negative cosine the lower bound does.
The actual denominator must be positive. -/
private theorem scaled_compare {n l u c q t d : ℝ} (hq : 0 < q) (hd : 0 < d)
    (hn : n ≤ t*q^2) (hl : l ≤ d^2*q^4) (hu : d^2*q^4 ≤ u)
    (hp : 0 ≤ c → 0 ≤ n ∧ c^2*u ≤ n^2*q^2)
    (hm : c < 0 → 0 ≤ n ∨ n^2*q^2 ≤ c^2*l) :
    c / q ≤ t / d := by
  apply (div_le_div_iff₀ hq hd).mpr
  apply le_of_mul_le_mul_right _ hq
  rw [mul_assoc t, ← sq]
  refine le_trans ?_ hn
  apply le_of_mul_le_mul_right _ hq
  by_cases hc : 0 ≤ c
  · obtain ⟨h0,h1⟩ := hp hc
    refine le_of_sq_le_sq ?_ (mul_nonneg h0 hq.le)
    calc
      (c*d*q*q)^2 = c^2 * (d^2*q^4) := by ring
      _ ≤ c^2*u := mul_le_mul_of_nonneg_left hu (sq_nonneg c)
      _ ≤ n^2*q^2 := h1
      _ = (n*q)^2 := by ring
  · have hc' := lt_of_not_ge hc
    have hc0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc'.le hd.le) hq.le) hq.le
    rcases hm hc' with h0 | h1
    · exact hc0.trans (mul_nonneg h0 hq.le)
    · apply neg_le_neg_iff.mp
      refine le_of_sq_le_sq ?_ (neg_nonneg.mpr hc0)
      calc
        (-(n*q))^2 = n^2*q^2 := by ring
        _ ≤ c^2*l := h1
        _ ≤ c^2 * (d^2*q^4) := mul_le_mul_of_nonneg_left hl (sq_nonneg c)
        _ = (-(c*d*q*q))^2 := by ring

theorem aok_sound {n ld ud : Int} {k : Nat} {t d : ℝ}
    (check : aok n ld ud k = true) (hd : 0 < d)
    (hn : (n:ℝ) ≤ t * (2^72)^2) (hl : (ld:ℝ) ≤ d^2 * (2^72)^4)
    (hu : d^2 * (2^72)^4 ≤ (ud:ℝ)) :
    Real.arccos (t / d) ≤ (k:ℝ)/1024 := by
  simp only [aok, Bool.and_eq_true, decide_eq_true_eq] at check
  obtain ⟨hk,hc⟩ := check
  apply angle_upper hk
  refine scaled_compare (by positivity) hd hn hl hu ?_ ?_
  · intro h
    have hi : 0 ≤ cosHi k := by exact_mod_cast h
    simp only [if_pos hi,decide_eq_true_eq] at hc
    exact_mod_cast hc
  · intro h
    have hi : cosHi k < 0 := by exact_mod_cast h
    simp only [if_neg (not_le_of_gt hi),decide_eq_true_eq] at hc
    exact_mod_cast hc

end Thomson.Graph18
#print axioms Thomson.Graph18.aok_sound
