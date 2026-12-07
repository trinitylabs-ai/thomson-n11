import Mathlib
import GlobalGeometry

/-!
# A global minimiser of the Coulomb energy exists

`Thomson.energy` is only meaningful on collision-free configurations, and the
collision-free set is not compact.  The standard argument is formalised here:
configurations whose energy does not exceed that of a fixed admissible
configuration keep all pairs uniformly separated, so the minimisation can be
carried out on a compact set on which the energy is continuous.

This discharges OBLIGATION 1 of `N11ShellBridge.lean` for the actual energy
(for every `n` that admits one admissible configuration).  No numerical
certificate is used.  Written by Claude (advisory); not yet compiled when
first added.  No `sorry` or new `axiom` occurs in this file.
-/

namespace Thomson
open Finset

theorem energy_nonneg {n : ℕ} (p : Configuration n) : 0 ≤ energy p := by
  unfold energy
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact one_div_nonneg.mpr (Real.sqrt_nonneg _)
  · exact le_refl 0

/-- Each pair term is bounded by the whole energy. -/
theorem pair_term_le_energy {n : ℕ} (p : Configuration n) {i j : Fin n} (hij : i < j) :
    1 / Real.sqrt (sqDistance (p i) (p j)) ≤ energy p := by
  unfold energy
  have hnn : ∀ a b : Fin n,
      0 ≤ (if a < b then 1 / Real.sqrt (sqDistance (p a) (p b)) else 0) := by
    intro a b
    split_ifs
    · exact one_div_nonneg.mpr (Real.sqrt_nonneg _)
    · exact le_refl 0
  calc 1 / Real.sqrt (sqDistance (p i) (p j))
      = (if i < j then 1 / Real.sqrt (sqDistance (p i) (p j)) else 0) := by
        rw [if_pos hij]
    _ ≤ ∑ b : Fin n, (if i < b then 1 / Real.sqrt (sqDistance (p i) (p b)) else 0) :=
        Finset.single_le_sum
          (f := fun b : Fin n => if i < b then 1 / Real.sqrt (sqDistance (p i) (p b)) else 0)
          (fun b _ => hnn i b) (Finset.mem_univ j)
    _ ≤ ∑ a : Fin n, ∑ b : Fin n,
          (if a < b then 1 / Real.sqrt (sqDistance (p a) (p b)) else 0) :=
        Finset.single_le_sum
          (f := fun a : Fin n =>
            ∑ b : Fin n, (if a < b then 1 / Real.sqrt (sqDistance (p a) (p b)) else 0))
          (fun a _ => Finset.sum_nonneg (fun b _ => hnn a b)) (Finset.mem_univ i)

/-- Configurations on the unit sphere whose pairs are separated by at least
`δ` in squared distance. -/
def separatedSet (n : ℕ) (δ : ℝ) : Set (Configuration n) :=
  {p | OnUnitSphere p ∧ ∀ i j : Fin n, i ≠ j → δ ≤ sqDistance (p i) (p j)}

theorem mem_separatedSet {n : ℕ} {δ : ℝ} {p : Configuration n} :
    p ∈ separatedSet n δ ↔
      OnUnitSphere p ∧ ∀ i j : Fin n, i ≠ j → δ ≤ sqDistance (p i) (p j) :=
  Iff.rfl

theorem continuous_sqDistance {n : ℕ} (i j : Fin n) :
    Continuous fun p : Configuration n => sqDistance (p i) (p j) := by
  unfold sqDistance
  fun_prop

theorem isCompact_separatedSet (n : ℕ) (δ : ℝ) : IsCompact (separatedSet n δ) := by
  have hbox : IsCompact (Set.pi Set.univ
      (fun _ : Fin n => Set.pi Set.univ (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  have hclosed : IsClosed (separatedSet n δ) := by
    have h1 : IsClosed {p : Configuration n | OnUnitSphere p} := by
      have he : {p : Configuration n | OnUnitSphere p}
          = ⋂ i : Fin n, {p : Configuration n | (∑ k : Fin 3, (p i k) ^ 2) = 1} := by
        ext p
        simp [OnUnitSphere]
      rw [he]
      exact isClosed_iInter (fun i => isClosed_eq (by fun_prop) continuous_const)
    have h2 : IsClosed
        {p : Configuration n | ∀ i j : Fin n, i ≠ j → δ ≤ sqDistance (p i) (p j)} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter (fun i => isClosed_iInter (fun j => isClosed_iInter
        (fun _ => isClosed_le continuous_const (continuous_sqDistance i j))))
    have he2 : separatedSet n δ = {p : Configuration n | OnUnitSphere p}
        ∩ {p : Configuration n | ∀ i j : Fin n, i ≠ j → δ ≤ sqDistance (p i) (p j)} := by
      ext p
      exact Iff.rfl
    rw [he2]
    exact h1.inter h2
  refine hbox.of_isClosed_subset hclosed ?_
  intro p hp
  rw [Set.mem_univ_pi]
  intro i
  rw [Set.mem_univ_pi]
  intro k
  have hsum : (∑ k' : Fin 3, (p i k') ^ 2) = 1 := (mem_separatedSet.mp hp).1 i
  have hk : (p i k) ^ 2 ≤ ∑ k' : Fin 3, (p i k') ^ 2 :=
    Finset.single_le_sum (f := fun k' : Fin 3 => (p i k') ^ 2)
      (fun k' _ => sq_nonneg _) (Finset.mem_univ k)
  rw [hsum] at hk
  rw [Set.mem_Icc]
  constructor <;> nlinarith [sq_nonneg (p i k - 1), sq_nonneg (p i k + 1)]

theorem continuousOn_energy_separatedSet {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun p : Configuration n => energy p) (separatedSet n δ) := by
  unfold energy
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  by_cases hij : i < j
  · simp only [if_pos hij]
    apply ContinuousOn.div continuousOn_const
    · exact (Real.continuous_sqrt.comp (continuous_sqDistance i j)).continuousOn
    · intro p hp
      exact (Real.sqrt_pos.2
        (lt_of_lt_of_le hδ ((mem_separatedSet.mp hp).2 i j (ne_of_lt hij)))).ne'
  · simp only [if_neg hij]
    exact continuousOn_const

/-- An admissible configuration with energy below `M` has all pairs separated
by at least `1 / M²` in squared distance. -/
theorem mem_separatedSet_of_energy_lt {n : ℕ} (p : Configuration n)
    (hs : OnUnitSphere p) (hc : NoCollisions p) {M : ℝ} (hM : 0 < M) (hE : energy p < M) :
    p ∈ separatedSet n (1 / M ^ 2) := by
  refine mem_separatedSet.mpr ⟨hs, ?_⟩
  have key : ∀ a b : Fin n, a < b → 1 / M ^ 2 ≤ sqDistance (p a) (p b) := by
    intro a b hab
    have hspos : 0 < sqDistance (p a) (p b) := sqDistance_pos (hc a b (ne_of_lt hab))
    have hr : 0 < Real.sqrt (sqDistance (p a) (p b)) := Real.sqrt_pos.2 hspos
    have hr2 : Real.sqrt (sqDistance (p a) (p b)) ^ 2 = sqDistance (p a) (p b) :=
      Real.sq_sqrt hspos.le
    have hterm : 1 / Real.sqrt (sqDistance (p a) (p b)) < M :=
      lt_of_le_of_lt (pair_term_le_energy p hab) hE
    have h1 : 1 < M * Real.sqrt (sqDistance (p a) (p b)) := (div_lt_iff₀ hr).mp hterm
    have h2 : 1 ≤ (M * Real.sqrt (sqDistance (p a) (p b))) ^ 2 := by nlinarith [h1]
    apply (div_le_iff₀ (pow_pos hM 2)).mpr
    calc (1 : ℝ) ≤ (M * Real.sqrt (sqDistance (p a) (p b))) ^ 2 := h2
      _ = sqDistance (p a) (p b) * M ^ 2 := by
          rw [mul_pow, hr2]
          ring
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [sqDistance_comm]
    exact key j i h

/-- If one admissible configuration exists, the energy attains its minimum
over all admissible configurations. -/
theorem exists_admissible_minimizer {n : ℕ} (p0 : Configuration n)
    (h0s : OnUnitSphere p0) (h0c : NoCollisions p0) :
    ∃ q : Configuration n, OnUnitSphere q ∧ NoCollisions q ∧
      ∀ p : Configuration n, OnUnitSphere p → NoCollisions p → energy q ≤ energy p := by
  have hE0 : 0 ≤ energy p0 := energy_nonneg p0
  have hM : 0 < energy p0 + 1 := by linarith
  have hδ : 0 < 1 / (energy p0 + 1) ^ 2 := by positivity
  have hlow : ∀ p : Configuration n, OnUnitSphere p → NoCollisions p →
      energy p ≤ energy p0 → p ∈ separatedSet n (1 / (energy p0 + 1) ^ 2) := by
    intro p hps hpc hle
    exact mem_separatedSet_of_energy_lt p hps hpc hM (by linarith)
  have hp0 : p0 ∈ separatedSet n (1 / (energy p0 + 1) ^ 2) := hlow p0 h0s h0c (le_refl _)
  obtain ⟨q, hqK, hqmin⟩ :=
    (isCompact_separatedSet n (1 / (energy p0 + 1) ^ 2)).exists_isMinOn ⟨p0, hp0⟩
      (continuousOn_energy_separatedSet hδ)
  have hqle : ∀ p ∈ separatedSet n (1 / (energy p0 + 1) ^ 2), energy q ≤ energy p :=
    isMinOn_iff.mp hqmin
  refine ⟨q, (mem_separatedSet.mp hqK).1, ?_, ?_⟩
  · intro i j hij heq
    have h := (mem_separatedSet.mp hqK).2 i j hij
    rw [heq] at h
    have hz : sqDistance (q j) (q j) = 0 := by simp [sqDistance]
    linarith
  · intro p hps hpc
    by_cases hle : energy p ≤ energy p0
    · exact hqle p (hlow p hps hpc hle)
    · have h1 : energy q ≤ energy p0 := hqle p0 hp0
      linarith [not_le.mp hle]

end Thomson

#print axioms Thomson.exists_admissible_minimizer
