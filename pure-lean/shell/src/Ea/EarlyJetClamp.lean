import EarlyJetBit
import EarlyJetKro

namespace Thomson.EarlyJet.Kro
open Finset Packed
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 4700

def Point.square (y : Point) := y.a^2 + y.b^2 + y.c^2 + y.d^2
def Point.bound (y : Point) (s : ℝ) := |y.a| ≤ s ∧ |y.b| ≤ s ∧ |y.c| ≤ s ∧ |y.d| ≤ s

theorem Point.bounds {s : ℝ} {y : Point} (hs : 0 ≤ s) (hp : y.square ≤ s^2) :
    y.bound s := by
  unfold Point.bound
  unfold Point.square at hp
  refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ hs <;> rw [sq_abs] <;>
    linarith only [hp,sq_nonneg y.a,sq_nonneg y.b,sq_nonneg y.c,sq_nonneg y.d]

theorem mono_bound {y : Point} {s : ℝ} (hs : 0 ≤ s) (hp : y.bound s)
    {m n : ℕ} (h : deg n ≤ m) : |val y m n| ≤ s^m := by
  rw [val,abs_mul,abs_mul,abs_mul,abs_pow,abs_pow,abs_pow,abs_pow]
  refine (mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp.1 _)
      (pow_le_pow_left₀ (abs_nonneg _) hp.2.1 _) (by positivity) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg _) hp.2.2.1 _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) hp.2.2.2 _) (by positivity) (by positivity)).trans ?_
  rw [←pow_add,←pow_add,←pow_add]
  have he : m-deg n + n%9 + n/9%9 + n/81 = m := by rw [add_assoc (m-deg n),add_assoc (m-deg n)]; exact Nat.sub_add_cancel h
  rw [he]

theorem Has.approx {m w t : ℕ} {a : Word} {x : ℝ} {y : Point}
    (h : Has w y m a x) (hm : m ≤ 8) (hb : bounded w 649 a t = true)
    {s : ℝ} (hs : 0 ≤ s) (hp : y.bound s) :
    |x| ≤ 649 * t * s^m := by
  obtain ⟨f,hf,he,hx,hsupp⟩ := h.digits hm
  have ht := signed hf he hb
  rw [hx]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (i : Fin 649) : |(f i:ℝ)*val y m i.val| ≤ (t:ℝ)*s^m := by
    by_cases hi : deg i.val ≤ m
    · rw [abs_mul]
      exact mul_le_mul (by exact_mod_cast ht i) (mono_bound hs hp hi) (abs_nonneg _) (by positivity)
    · rw [hsupp i hi,Int.cast_zero,zero_mul,abs_zero]
      positivity
  refine (sum_le_sum (s:=univ) fun i _ => hh i).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end Thomson.EarlyJet.Kro
