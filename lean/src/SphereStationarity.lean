import Mathlib
import FormalSpec

/-! Generic first-order Coulomb energy variation and tangent velocity lemmas
for `n` points on the unit sphere `S²`. -/

namespace ThomsonStationarity
open Thomson
set_option maxRecDepth 8192

theorem sum_antisymmetric_pairs {n : ℕ} (A : Fin n → Fin n → ℝ)
    (ha : ∀ i j, A j i = -A i j) (v : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, A i j * v i) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * (v i - v j) else 0 := by
  have hd (i : Fin n) : A i i = 0 := by linarith [ha i i]
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, A i j * v i) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then A i j * v i else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then A i j * v i else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp [hij, not_lt_of_ge hij.le]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have he : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst j
        simp [hd]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then A i j * v i else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then -A i j * v j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [ha i j]
  rw [hsplit, hswap]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem sqDistance_comm (p q : Fin 3 → ℝ) : sqDistance p q = sqDistance q p := by
  unfold sqDistance
  apply Finset.sum_congr rfl
  intro k _
  ring

noncomputable def force {n : ℕ} (p : Configuration n) (i : Fin n) (k : Fin 3) : ℝ :=
  ∑ j : Fin n, (p i k - p j k) * ((Real.sqrt (sqDistance (p i) (p j))) ^ 3)⁻¹

/-- Negative force contraction, with the sign of the energy derivative. -/
noncomputable def forceFirstVariation {n : ℕ} (p v : Configuration n) : ℝ :=
  -(∑ i : Fin n, ∑ k : Fin 3, force p i k * v i k)

def TangentVelocities {n : ℕ} (p v : Configuration n) : Prop :=
  ∀ i : Fin n, (∑ k : Fin 3, p i k * v i k) = 0

noncomputable def pairFirstVariation {n : ℕ} (p v : Configuration n) : ℝ :=
  -(∑ k : Fin 3, ∑ i : Fin n, ∑ j : Fin n, if i < j then
    (p i k - p j k) * ((Real.sqrt (sqDistance (p i) (p j))) ^ 3)⁻¹ * (v i k - v j k) else 0)

theorem force_pair_first_variation {n : ℕ} (p v : Configuration n) :
    forceFirstVariation p v = pairFirstVariation p v := by
  unfold forceFirstVariation pairFirstVariation force
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Finset.sum_mul]
  apply sum_antisymmetric_pairs
  intro i j
  rw [sqDistance_comm (p j) (p i)]
  ring

theorem pair_first_variation_order {n : ℕ} (p v : Configuration n) :
    pairFirstVariation p v =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then
        -(∑ k : Fin 3, (p i k - p j k) * (v i k - v j k)) *
          ((Real.sqrt (sqDistance (p i) (p j))) ^ 3)⁻¹ else 0 := by
  unfold pairFirstVariation
  have hp : (∑ k : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then (p i k - p j k) * ((Real.sqrt (sqDistance (p i) (p j))) ^ 3)⁻¹ *
        (v i k - v j k) else 0) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin 3,
      if i < j then (p i k - p j k) * ((Real.sqrt (sqDistance (p i) (p j))) ^ 3)⁻¹ *
        (v i k - v j k) else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [hp]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp [hij]

theorem sqDistance_hasDeriv {n : ℕ} (path : ℝ → Configuration n) (v : Configuration n)
    (t : ℝ) (hp : ∀ i k, HasDerivAt (fun x => path x i k) (v i k) t) (i j : Fin n) :
    HasDerivAt (fun x => sqDistance (path x i) (path x j))
      (2 * (∑ k : Fin 3, (path t i k - path t j k) * (v i k - v j k))) t := by
  have hd := HasDerivAt.fun_sum (u := Finset.univ)
    (fun k _ => ((hp i k).sub (hp j k)).pow 2)
  convert hd using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.sub_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem reciprocal_distance_hasDeriv {n : ℕ} (path : ℝ → Configuration n)
    (v : Configuration n) (t : ℝ)
    (hp : ∀ i k, HasDerivAt (fun x => path x i k) (v i k) t)
    (i j : Fin n) (hpos : 0 < sqDistance (path t i) (path t j)) :
    HasDerivAt (fun x => (Real.sqrt (sqDistance (path x i) (path x j)))⁻¹)
      (-(∑ k : Fin 3, (path t i k - path t j k) * (v i k - v j k)) *
        ((Real.sqrt (sqDistance (path t i) (path t j))) ^ 3)⁻¹) t := by
  have hs : Real.sqrt (sqDistance (path t i) (path t j)) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  convert ((sqDistance_hasDeriv path v t hp i j).sqrt hpos.ne').inv hs using 1 <;>
    field_simp [hs] <;> ring

theorem energy_hasDeriv {n : ℕ} (path : ℝ → Configuration n) (v : Configuration n)
    (t : ℝ) (hp : ∀ i k, HasDerivAt (fun x => path x i k) (v i k) t)
    (hpos : ∀ i j, i ≠ j → 0 < sqDistance (path t i) (path t j)) :
    HasDerivAt (fun x => energy (path x)) (forceFirstVariation (path t) v) t := by
  rw [force_pair_first_variation, pair_first_variation_order]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij]
    simpa only [one_div] using reciprocal_distance_hasDeriv path v t hp i j
      (hpos i j (ne_of_lt hij))
  · simp only [if_neg hij]
    exact hasDerivAt_const t 0

theorem sphere_path_tangent {n : ℕ} (path : ℝ → Configuration n) (v : Configuration n)
    (t : ℝ) (hp : ∀ i k, HasDerivAt (fun x => path x i k) (v i k) t)
    (hsphere : ∀ x, OnUnitSphere (path x)) : TangentVelocities (path t) v := by
  intro i
  have hd := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => (hp i k).pow 2)
  have he : (fun x : ℝ => ∑ k : Fin 3, (path x i k) ^ 2) = fun _ => (1 : ℝ) :=
    funext (fun x => hsphere x i)
  change HasDerivAt (fun x : ℝ => ∑ k : Fin 3, (path x i k) ^ 2) _ t at hd
  rw [he] at hd
  have hz := hd.unique (hasDerivAt_const t (1 : ℝ))
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one] at hz
  have hsum : (∑ k : Fin 3, (2 : ℝ) * path t i k * v i k) =
      2 * (∑ k : Fin 3, path t i k * v i k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hsum] at hz
  linarith [hz]

end ThomsonStationarity
