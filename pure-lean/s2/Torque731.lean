import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

open Matrix Finset

namespace Thomson.R731

noncomputable section

/-! Rotation lower bound for the common G724/G726 row, DERIVATION.md §3.
Use w = Rᵢ × Xᵢ and complete the square with + (1/5) w × Rⱼ.
Summing over *all* rows cancels the mixed term. Subtract the full
contribution of row i before estimating the remaining rows by the cap. -/

def tqTorque (t : ℝ) : ℝ :=
  t + (2 * (1 / 5) - 6.446 * (1 / 5)^2) * t * (1 - t / 4)

def tqGap (X R : Fin 11 → Fin 3 → ℝ) (i j : Fin 11) (t : ℝ) : ℝ :=
  (1 + (1 / 5) * (1 - t / 2)) * (∑ k, X i k * R j k) -
    (1 / 5) * (∑ k, R i k * R j k) - 0.566898

private def tqResidual (w x r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (x - r) + (1 / 5 : ℝ) • (w ⨯₃ r)

private lemma tqSq (v : Fin 3 → ℝ) : v ⬝ᵥ v = ∑ k, v k ^ 2 := by
  simp only [dotProduct, sq]

private lemma tqUnit {v : Fin 3 → ℝ} (hv : ∑ k, v k ^ 2 = 1) : v ⬝ᵥ v = 1 :=
  (tqSq v).trans hv

private lemma tqUnitDot {x r : Fin 3 → ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (hr : ∑ k, r k ^ 2 = 1) :
    x ⬝ᵥ r = 1 - (∑ k, (x k - r k) ^ 2) / 2 := by
  change x ⬝ᵥ r = 1 - (∑ k, (x - r) k ^ 2) / 2
  rw [← tqSq, sub_dotProduct, dotProduct_sub, dotProduct_sub, tqUnit hx, tqUnit hr,
    dotProduct_comm r x]
  ring

private lemma tqAxisSq {x r : Fin 3 → ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (hr : ∑ k, r k ^ 2 = 1) :
    let t := ∑ k, (x k - r k) ^ 2
    (r ⨯₃ x) ⬝ᵥ (r ⨯₃ x) = t * (1 - t / 4) := by
  dsimp only
  rw [cross_dot_cross, tqUnit hr, tqUnit hx, dotProduct_comm r x, tqUnitDot hx hr]
  ring

private lemma tqCancel (X R : Fin 11 → Fin 3 → ℝ)
    (hsym : ∀ a b, (∑ j, X j a * R j b) = ∑ j, X j b * R j a) :
    (∑ j, R j ⨯₃ X j) = 0 := by
  have h (a b : Fin 3) : (∑ j, R j a * X j b) - (∑ j, R j b * X j a) = 0 := by
    simp_rw [mul_comm (R _ _) (X _ _)]
    exact sub_eq_zero.mpr (hsym b a)
  funext k
  rw [Finset.sum_apply]
  fin_cases k <;> simp [cross_apply, Finset.sum_sub_distrib, h]

private lemma tqExpand (w x r : Fin 3 → ℝ) (hr : ∑ k, r k ^ 2 = 1) :
    tqResidual w x r ⬝ᵥ tqResidual w x r =
    (∑ k, (x k - r k) ^ 2) + (2 / 5) * (w ⬝ᵥ (r ⨯₃ x)) +
      (1 / 5)^2 * (w ⬝ᵥ w - (r ⬝ᵥ w)^2) := by
  have h : (x - r) ⬝ᵥ (w ⨯₃ r) = w ⬝ᵥ (r ⨯₃ x) := by
    rw [sub_dotProduct, dot_cross_self, sub_zero, triple_product_permutation]
  unfold tqResidual
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_smul, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_comm (w ⨯₃ r) (x - r), h, cross_dot_cross,
    tqUnit hr, dotProduct_comm w r, tqSq (x - r)]
  simp only [smul_eq_mul, Pi.sub_apply]
  ring

private lemma tqMainRow {x r : Fin 3 → ℝ} (hr : ∑ k, r k ^ 2 = 1) :
    let w := r ⨯₃ x
    tqResidual w x r ⬝ᵥ tqResidual w x r =
      (∑ k, (x k - r k) ^ 2) + ((2 / 5) + (1 / 5)^2) * (w ⬝ᵥ w) := by
  dsimp only
  rw [tqExpand _ _ _ hr, dot_self_cross]
  ring

private lemma tqAllRows (X R : Fin 11 → Fin 3 → ℝ)
    (hr : ∀ j, ∑ k, R j k ^ 2 = 1)
    (hsym : ∀ a b, (∑ j, X j a * R j b) = ∑ j, X j b * R j a)
    (hf : ∀ v : Fin 3 → ℝ, (11 / 3 - 0.11217) * (∑ k, v k ^ 2) ≤
      ∑ j, (∑ k, R j k * v k) ^ 2) (w : Fin 3 → ℝ) :
    (∑ j, tqResidual w (X j) (R j) ⬝ᵥ tqResidual w (X j) (R j)) ≤
      (∑ j, ∑ k, (X j k - R j k) ^ 2) + (1 / 5)^2 * (1 + 6.446) * (w ⬝ᵥ w) := by
  have hzero : (∑ j, w ⬝ᵥ (R j ⨯₃ X j)) = 0 := by
    rw [← dotProduct_sum, tqCancel X R hsym, dotProduct_zero]
  have hframe : (11 / 3 - 0.11217) * (w ⬝ᵥ w) ≤ ∑ j, (R j ⬝ᵥ w) ^ 2 := by
    rw [tqSq]
    exact hf w
  have hw : 0 ≤ w ⬝ᵥ w := by
    rw [tqSq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (j : Fin 11) := tqExpand w (X j) (R j) (hr j)
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hzero, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith only [hframe, hw]

private lemma tqProj {x y : Fin 3 → ℝ} {g : ℝ}
    (hx : ∑ k, x k ^ 2 = 1) (hg : g ≤ -(x ⬝ᵥ y)) :
    (max 0 g)^2 ≤ y ⬝ᵥ y := by
  have hc : (x ⬝ᵥ y)^2 ≤ y ⬝ᵥ y := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ x y
    rw [hx, one_mul, ← tqSq] at h
    exact h
  apply le_trans _ hc
  rcases le_total 0 g with h | h
  · rw [max_eq_right h, ← neg_sq (x ⬝ᵥ y)]
    exact (sq_le_sq₀ h (h.trans hg)).mpr hg
  · rw [max_eq_left h, zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

private lemma tqOneCap (X R : Fin 11 → Fin 3 → ℝ) (i j : Fin 11)
    (hx : ∑ k, X i k ^ 2 = 1) (hr : ∑ k, R i k ^ 2 = 1)
    (hcap : (∑ k, X i k * X j k) ≤ 0.566898) :
    let t := ∑ k, (X i k - R i k) ^ 2
    let w := R i ⨯₃ X i
    (max 0 (tqGap X R i j t))^2 ≤
      tqResidual w (X j) (R j) ⬝ᵥ tqResidual w (X j) (R j) := by
  dsimp only
  apply tqProj hx
  change X i ⬝ᵥ X j ≤ 0.566898 at hcap
  unfold tqResidual
  rw [dotProduct_add, dotProduct_sub, dotProduct_smul, cross_cross_eq_smul_sub_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, tqUnit hx, tqUnitDot hx hr]
  simp only [smul_eq_mul, tqGap, dotProduct] at *
  linarith only [hcap]

/-- Squared chord bound for any chosen site, assuming a symmetric cross frame.
Only the ten pair inequalities incident to this site are needed. -/
theorem tqPhysical (X R : Fin 11 → Fin 3 → ℝ) (i : Fin 11)
    (hx : ∀ j, ∑ k, X j k ^ 2 = 1)
    (hr : ∀ j, ∑ k, R j k ^ 2 = 1)
    (hsym : ∀ a b, (∑ j, X j a * R j b) = ∑ j, X j b * R j a)
    (hf : ∀ v : Fin 3 → ℝ, (11 / 3 - 0.11217) * (∑ k, v k ^ 2) ≤
      ∑ j, (∑ k, R j k * v k) ^ 2)
    (hcap : ∀ j, j ≠ i → (∑ k, X i k * X j k) ≤ 0.566898) :
    let t := ∑ k, (X i k - R i k) ^ 2
    tqTorque t + (∑ j ∈ univ.erase i, (max 0 (tqGap X R i j t))^2) ≤
      ∑ j, ∑ k, (X j k - R j k) ^ 2 := by
  let w := R i ⨯₃ X i
  let e (j : Fin 11) := tqResidual w (X j) (R j)
  let t := ∑ k, (X i k - R i k) ^ 2
  have hrest : (∑ j ∈ univ.erase i, (max 0 (tqGap X R i j t))^2) ≤
      ∑ j ∈ univ.erase i, e j ⬝ᵥ e j := by
    refine Finset.sum_le_sum fun j hj => ?_
    exact tqOneCap X R i j (hx i) (hr i) (hcap j (mem_erase.mp hj).1)
  rw [sum_erase_eq_sub (f := fun j => e j ⬝ᵥ e j) (mem_univ i)] at hrest
  have hfull : (∑ j, e j ⬝ᵥ e j) ≤ (∑ j, ∑ k, (X j k - R j k) ^ 2) +
      (1 / 5)^2 * (1 + 6.446) * (w ⬝ᵥ w) := tqAllRows X R hr hsym hf w
  have hmain : e i ⬝ᵥ e i = t + ((2 / 5) + (1 / 5)^2) * (w ⬝ᵥ w) :=
    tqMainRow (hr i)
  have haxis : w ⬝ᵥ w = t * (1 - t / 4) := tqAxisSq (hx i) (hr i)
  change tqTorque t + (∑ j ∈ univ.erase i, (max 0 (tqGap X R i j t))^2) ≤ _
  unfold tqTorque
  linarith only [hrest, hfull, hmain, haxis]

/-- Scalar cutoff used before entering the finite interval calculation. -/
theorem tqSmall {t d : ℝ} (htd : t ≤ d) (h : tqTorque t ≤ d) (hd : d < 0.523) :
    t < 0.47 := by
  by_contra! ht
  have hprod := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (htd.trans hd.le))
  unfold tqTorque at h
  linarith only [hprod, ht, h, hd]

/-- For the short-chord branch every site satisfies the strict cutoff. -/
theorem tqPhysicalSmall (X R : Fin 11 → Fin 3 → ℝ) (i : Fin 11)
    (hx : ∀ j, ∑ k, X j k ^ 2 = 1)
    (hr : ∀ j, ∑ k, R j k ^ 2 = 1)
    (hsym : ∀ a b, (∑ j, X j a * R j b) = ∑ j, X j b * R j a)
    (hf : ∀ v : Fin 3 → ℝ, (11 / 3 - 0.11217) * (∑ k, v k ^ 2) ≤
      ∑ j, (∑ k, R j k * v k) ^ 2)
    (hcap : ∀ j, j ≠ i → (∑ k, X i k * X j k) ≤ 0.566898)
    (hd : (∑ j, ∑ k, (X j k - R j k) ^ 2) < 0.523) :
    (∑ k, (X i k - R i k) ^ 2) < 0.47 := by
  refine tqSmall ?_ ?_ hd
  · exact Finset.single_le_sum (f := fun j => ∑ k, (X j k - R j k) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  · exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (tqPhysical X R i hx hr hsym hf hcap)

end
end Thomson.R731

#print axioms Thomson.R731.tqPhysical
#print axioms Thomson.R731.tqPhysicalSmall
