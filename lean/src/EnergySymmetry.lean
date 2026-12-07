import Mathlib
import GlobalGeometry

/-!
# Symmetries of the Coulomb energy

The energy, the unit-sphere condition and the no-collision condition are
invariant under

* relabelling of the points (`energy_reindex`), and
* every linear map of `ℝ³` whose columns are orthonormal (`energy_rotate`),
  which covers rotations and reflections.

These are the facts `act_energy` and `act_cap`-type obligations of
`N11ShellBridge.lean` need for the actual energy.  Generic in the number of
points.  No numerical certificate is used.  Written by Claude (advisory).
No `sorry` or new `axiom` occurs in this file.
-/

namespace Thomson
open Finset

/-! ### Relabelling -/

/-- A symmetric array summed over off-diagonal entries is twice its sum over
ordered pairs `i < j`. -/
theorem offDiag_sum_eq {n : ℕ} (D : Fin n → Fin n → ℝ) (hD : ∀ i j, D i j = D j i) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else D i j)
      = 2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then D i j else 0 := by
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else D i j) =
      (∑ i : Fin n, ∑ j : Fin n, if i < j then D i j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then D i j else 0) := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp [hij, not_lt_of_ge hij.le, ne_of_lt hij]
    · by_cases hji : j < i
      · simp [hij, hji, (ne_of_lt hji).symm]
      · have he : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
        subst he
        simp
  have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then D i j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then D i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hD j i]
  rw [hsplit, hswap]
  ring

theorem two_mul_energy {n : ℕ} (p : Configuration n) :
    2 * energy p = ∑ i : Fin n, ∑ j : Fin n,
      if i = j then 0 else 1 / Real.sqrt (sqDistance (p i) (p j)) := by
  have h := offDiag_sum_eq (fun i j : Fin n => 1 / Real.sqrt (sqDistance (p i) (p j)))
    (fun i j => by
      show 1 / Real.sqrt (sqDistance (p i) (p j)) = 1 / Real.sqrt (sqDistance (p j) (p i))
      rw [sqDistance_comm])
  unfold energy
  exact h.symm

/-- The energy does not depend on the labelling of the points. -/
theorem energy_reindex {n : ℕ} (p : Configuration n) (σ : Equiv.Perm (Fin n)) :
    energy (p ∘ σ) = energy p := by
  have h1 := two_mul_energy (p ∘ σ)
  have h2 := two_mul_energy p
  have h3 : (∑ i : Fin n, ∑ j : Fin n,
        if i = j then 0 else 1 / Real.sqrt (sqDistance ((p ∘ σ) i) ((p ∘ σ) j)))
      = ∑ i : Fin n, ∑ j : Fin n,
        if i = j then 0 else 1 / Real.sqrt (sqDistance (p i) (p j)) := by
    apply Fintype.sum_equiv σ
    intro i
    apply Fintype.sum_equiv σ
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
      simp [hij, hne]
  linarith

/-! ### Rotations and reflections -/

/-- Action of a `3 × 3` array on a point. -/
def lin (A : Fin 3 → Fin 3 → ℝ) (a : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => ∑ l : Fin 3, A k l * a l

/-- The columns of `A` are orthonormal. -/
def ColumnsOrthonormal (A : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ l m : Fin 3, (∑ k : Fin 3, A k l * A k m) = if l = m then 1 else 0

theorem sqDistance_lin (A : Fin 3 → Fin 3 → ℝ) (hA : ColumnsOrthonormal A)
    (a b : Fin 3 → ℝ) : sqDistance (lin A a) (lin A b) = sqDistance a b := by
  have h00 : A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 := by
    have h := hA 0 0
    rw [Fin.sum_univ_three, if_pos rfl] at h
    exact h
  have h11 : A 0 1 * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1 = 1 := by
    have h := hA 1 1
    rw [Fin.sum_univ_three, if_pos rfl] at h
    exact h
  have h22 : A 0 2 * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2 = 1 := by
    have h := hA 2 2
    rw [Fin.sum_univ_three, if_pos rfl] at h
    exact h
  have h01 : A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 := by
    have h := hA 0 1
    rw [Fin.sum_univ_three, if_neg (by decide)] at h
    exact h
  have h02 : A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 := by
    have h := hA 0 2
    rw [Fin.sum_univ_three, if_neg (by decide)] at h
    exact h
  have h12 : A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0 := by
    have h := hA 1 2
    rw [Fin.sum_univ_three, if_neg (by decide)] at h
    exact h
  simp only [sqDistance, lin, Fin.sum_univ_three]
  linear_combination (a 0 - b 0) ^ 2 * h00 + (a 1 - b 1) ^ 2 * h11 + (a 2 - b 2) ^ 2 * h22
    + 2 * (a 0 - b 0) * (a 1 - b 1) * h01 + 2 * (a 0 - b 0) * (a 2 - b 2) * h02
    + 2 * (a 1 - b 1) * (a 2 - b 2) * h12

theorem lin_zero (A : Fin 3 → Fin 3 → ℝ) : lin A 0 = 0 := by
  funext k
  simp [lin]

theorem sqNorm_lin (A : Fin 3 → Fin 3 → ℝ) (hA : ColumnsOrthonormal A) (a : Fin 3 → ℝ) :
    (∑ k : Fin 3, (lin A a k) ^ 2) = ∑ k : Fin 3, (a k) ^ 2 := by
  have h := sqDistance_lin A hA a 0
  rw [lin_zero] at h
  simpa [sqDistance] using h

/-- Simultaneous linear image of all points. -/
def rotate {n : ℕ} (A : Fin 3 → Fin 3 → ℝ) (p : Configuration n) : Configuration n :=
  fun i => lin A (p i)

/-- The energy is invariant under rotations and reflections. -/
theorem energy_rotate {n : ℕ} (A : Fin 3 → Fin 3 → ℝ) (hA : ColumnsOrthonormal A)
    (p : Configuration n) : energy (rotate A p) = energy p := by
  simp only [energy, rotate, sqDistance_lin A hA]

theorem onUnitSphere_rotate {n : ℕ} (A : Fin 3 → Fin 3 → ℝ) (hA : ColumnsOrthonormal A)
    (p : Configuration n) (hp : OnUnitSphere p) : OnUnitSphere (rotate A p) := by
  intro i
  show (∑ k : Fin 3, (lin A (p i) k) ^ 2) = 1
  rw [sqNorm_lin A hA]
  exact hp i

theorem noCollisions_rotate {n : ℕ} (A : Fin 3 → Fin 3 → ℝ) (hA : ColumnsOrthonormal A)
    (p : Configuration n) (hp : NoCollisions p) : NoCollisions (rotate A p) := by
  intro i j hij heq
  have h1 : sqDistance (lin A (p i)) (lin A (p j)) = 0 := by
    have heq' : lin A (p i) = lin A (p j) := heq
    rw [heq']
    simp [sqDistance]
  rw [sqDistance_lin A hA] at h1
  have h3 := sqDistance_pos (hp i j hij)
  linarith

end Thomson

#print axioms Thomson.energy_reindex
#print axioms Thomson.energy_rotate
