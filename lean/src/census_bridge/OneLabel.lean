import PhysicalRootHandoff
import RadiusCover
import Mathlib.Tactic

namespace Thomson.DelaunayHandoff.Labelled
open ThomsonStationarity N11ArchiveKernel

theorem radius_reindex {p : Configuration 11} {r : ℝ} (h : CoveringRadius.HasRadius p r)
    (σ : Equiv.Perm (Fin 11)) : CoveringRadius.HasRadius (p ∘ σ) r := by
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := h.2.2.1 y hy
    exact ⟨σ.symm i, by simpa using hi⟩
  · obtain ⟨y,hy,ha⟩ := h.2.2.2
    exact ⟨y,hy,fun i => ha (σ i)⟩

theorem angles_reindex (p : Configuration 11) (σ : Equiv.Perm (Fin 11)) :
    orbitAngleSquares (p ∘ σ) = orbitAngleSquares p := by
  ext x
  simp only [orbitAngleSquares, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨τ,B,h,hx⟩
    exact ⟨τ.trans σ,B,h,hx⟩
  · rintro ⟨τ,B,h,hx⟩
    refine ⟨τ.trans σ.symm,B,h,?_⟩
    simpa only [angleSqAtPose, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply] using hx

private theorem energy_path_deriv {n : ℕ} (p v : Configuration n) (hp : NoCollisions p) :
    HasDerivAt (fun t : ℝ => energy (variation p v t)) (forceFirstVariation p v) 0 := by
  have hd : ∀ i k, HasDerivAt (fun x : ℝ => variation p v x i k) (v i k) 0 :=
    fun i k => variation_hasDerivAt p v i k
  have hpos : ∀ i j, i ≠ j → 0 < sqDistance (variation p v 0 i) (variation p v 0 j) := by
    intro i j h
    rw [variation_zero]
    exact sqDistance_pos (hp i j h)
  simpa only [variation_zero] using energy_hasDeriv (variation p v) v 0 hd hpos

theorem stationary_reindex {n : ℕ} {p : Configuration n} (hp : NoCollisions p)
    (hs : Stationary p) (σ : Equiv.Perm (Fin n)) : Stationary (p ∘ σ) := by
  intro v hv
  have tang : TangentVelocities p (v ∘ σ.symm) := by
    intro i
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hv (σ.symm i)
  have paths : (fun t : ℝ => energy (variation (p ∘ σ) v t)) =
      (fun t => energy (variation p (v ∘ σ.symm) t)) := by
    funext t
    have re : variation (p ∘ σ) v t = (variation p (v ∘ σ.symm) t) ∘ σ := by
      funext i k
      simp only [variation, Function.comp_apply, Equiv.symm_apply_apply]
    rw [re, energy_reindex]
  have a := energy_path_deriv (p ∘ σ) v (noCollisions_reindex p σ hp)
  have b := energy_path_deriv p (v ∘ σ.symm) hp
  rw [paths] at a
  exact (a.unique b).trans (hs (v ∘ σ.symm) tang)

theorem competitive_reindex {p : Configuration 11} (h : Competitive p)
    (σ : Equiv.Perm (Fin 11)) : Competitive (p ∘ σ) := by
  exact ⟨sphere_reindex p σ h.1, noCollisions_reindex p σ h.2.1,
    stationary_reindex h.2.1 h.2.2.1 σ, (energy_reindex p σ).le.trans h.2.2.2⟩

theorem outside_reindex {p : Configuration 11} {r : ℝ} (h : Outside (WithinRadius r) p)
    (σ : Equiv.Perm (Fin 11)) : Outside (WithinRadius r) (p ∘ σ) := by
  simpa only [Outside, PhysicalCore, WithinRadius, angles_reindex] using h

/-- One permutation applies to the entire geometric predicate, including its marked
face, pair bounds and any root cut. No independent permutations of individual rows are allowed. -/
theorem outside_of_labelled_prices {r : ℝ} (cell : ℕ → Configuration 11 → Prop)
    (place : ∀ p, Competitive p → Outside (WithinRadius r) p →
      ∃ g ∈ degreeSixIds.toFinset, ∃ σ : Equiv.Perm (Fin 11), cell g (p ∘ σ))
    (price : ∀ g ∈ degreeSixIds.toFinset, ∀ q, Competitive q →
      Outside (WithinRadius r) q → cell g q → False) : OutsideExcluded (WithinRadius r) := by
  intro p h x
  obtain ⟨g,hg,σ,c⟩ := place p h x
  exact price g hg (p ∘ σ) (competitive_reindex h σ) (outside_reindex x σ) c

#print axioms radius_reindex
#print axioms angles_reindex
#print axioms stationary_reindex
#print axioms outside_of_labelled_prices
end Thomson.DelaunayHandoff.Labelled
