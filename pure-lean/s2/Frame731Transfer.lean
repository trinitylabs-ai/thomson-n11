import Frame731Defs

/-! Express the frame anisotropy directly in terms of the labeled Gram
matrix. In particular it is independent of the orthogonal pose. -/
namespace Thomson.R731
open Finset

theorem fr_sq_gram (X : Fin 11 → Fin 3 → ℝ) (hX : ∀ i, ∑ k, (X i k)^2 = 1) :
    frSq (frA X) = (∑ i, ∑ j, (∑ k, X i k * X j k)^2) - 121/3 := by
  let M := fun k l => ∑ i, X i k * X i l
  have hM : (∑ i, ∑ j, (∑ k, X i k * X j k)^2) = ∑ k, ∑ l, (M k l)^2 := by
    simp only [M, sq, sum_mul_sum]
    calc
      _ = ∑ i, ∑ k, ∑ l, ∑ j, X i k * X j k * (X i l * X j l) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
  have ht : (∑ k, M k k) = 11 := by
    simp only [M, ← sq]
    rw [sum_comm]
    norm_num [hX]
  have h k l : (frA X k l)^2 = (M k l)^2 +
      (if k = l then (11/3)^2 - 22/3 * M k k else 0) := by
    by_cases he : k = l
    · subst l; simp only [frA, M, if_true]; ring
    simp [frA, M, he]
  rw [hM]
  simp only [frSq, h, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_sub_distrib,
    ← mul_sum, ht]
  norm_num
  ring

theorem fr_ip_of_gram (X Y R : Fin 11 → Fin 3 → ℝ)
    (hg : ∀ i j, (∑ k, X i k * X j k) = ∑ k, Y i k * Y j k) :
    frIP X R = frIP Y R := by
  simp only [frIP, hg]

theorem fr_sq_of_gram (X Y : Fin 11 → Fin 3 → ℝ)
    (hX : ∀ i, ∑ k, (X i k)^2 = 1) (hY : ∀ i, ∑ k, (Y i k)^2 = 1)
    (hg : ∀ i j, (∑ k, X i k * X j k) = ∑ k, Y i k * Y j k) :
    frSq (frA X) = frSq (frA Y) := by
  rw [fr_sq_gram X hX, fr_sq_gram Y hY]
  simp only [hg]


/-- Half the ordered Gram discrepancy expressed in the common linear row
and the two nonnegative frame anisotropies. -/
theorem fr_dist_identity (X R : Fin 11 → Fin 3 → ℝ)
    (hx : ∀ i, ∑ k, X i k ^ 2 = 1) (hr : ∀ i, ∑ k, R i k ^ 2 = 1) :
    (∑ i, ∑ j, ((∑ k, X i k * X j k) - (∑ k, R i k * R j k))^2)/2 =
      88/3 - 2 * frIP X R + (frSq (frA X) + frSq (frA R))/2 := by
  have h (a b : ℝ) : (a-b)^2 = a^2 + b^2 - 2*(a*b) := by ring
  rw [fr_sq_gram X hx, fr_sq_gram R hr]
  simp only [frIP, h, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

/-- The IP ceiling also controls the six discrepancy rows, even if the
positive frame anisotropy terms are discarded. -/
theorem fr_dist_sq (X R : Fin 11 → Fin 3 → ℝ)
    (hx : ∀ i, ∑ k, X i k ^ 2 = 1) (hr : ∀ i, ∑ k, R i k ^ 2 = 1)
    (hip : frIP X R ≤ 13.81545) :
    1.70243 ≤ (∑ i, ∑ j, ((∑ k, X i k * X j k) - (∑ k, R i k * R j k))^2)/2 := by
  have hn (A : Fin 3 → Fin 3 → ℝ) : 0 ≤ frSq A :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [fr_dist_identity X R hx hr]
  linarith only [hn (frA X), hn (frA R), hip]

end Thomson.R731
#print axioms Thomson.R731.fr_sq_gram
#print axioms Thomson.R731.fr_ip_of_gram
#print axioms Thomson.R731.fr_sq_of_gram
#print axioms Thomson.R731.fr_dist_identity
#print axioms Thomson.R731.fr_dist_sq
