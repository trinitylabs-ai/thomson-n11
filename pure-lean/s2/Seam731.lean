import Lookup731
import Physical731
import RefMatch731

namespace Thomson.R731
open Finset
set_option maxHeartbeats 800000
theorem allReady : Ready :=
  fun i => ⟨tables i,all_rows i,fun q => ⟨forest i q,forest_ok i q⟩⟩

noncomputable def harmonic2 (X : Sites) : ℝ :=
  ∑ i, ∑ j, (3*(∑ k, X i k * X j k)^2-1)/2

theorem harmonic_identity (X : Sites) (hu : ∀ i, ∑ k, X i k^2 = 1) :
    harmonic2 X = S2 X := by
  unfold S2 harmonic2
  rw [fr_sq_gram X hu]
  simp only [div_eq_mul_inv, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

theorem harmonic_relabel (p : Sites) (σ : Equiv.Perm (Fin 11)) :
    harmonic2 (p ∘ σ) = harmonic2 p := by
  let f := fun i j => (3*(∑ k, p i k * p j k)^2-1)/2
  change (∑ i, ∑ j, f (σ i) (σ j)) = ∑ i, ∑ j, f i j
  simp only [Equiv.sum_comp σ]
  exact Equiv.sum_comp σ (fun i => ∑ j, f i j)

theorem seam731 (p : Sites)
    (hu : ∀ i, ∑ k, p i k ^ 2 = 1)
    (ha : harmonic2 p ≤ 0.119900252590087)
    (cap : ∀ i j, i ≠ j → (∑ k, p i k*p j k) ≤ 0.566898)
    (far : ¬ sInf (refOrbitSquares p) ≤ (1170599/1600000 : ℝ)^2)
    (σ : Equiv.Perm (Fin 11)) :
    frIP (p ∘ σ) refCorrected ≤ 13.81545 ∧
    1.70243 ≤ Qdist (p ∘ σ) refCorrected := by
  have hp (i) : ∑ k, (p ∘ σ) i k ^ 2 = 1 := hu (σ i)
  apply posed_bound allReady (p ∘ σ) refCorrected hp refCorrected_unit refCorrected_mem
  · rwa [← harmonic_identity _ hp, harmonic_relabel]
  · exact fun i j h => cap (σ i) (σ j) (σ.injective.ne h)
  · exact fun B hB hy => refFar_chord p σ B hB far hy
end Thomson.R731
#print axioms Thomson.R731.seam731
#check Thomson.R731.seam731
