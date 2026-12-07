import Mathlib
import N11OuterTheorem
import N11ChartCoverageWide
import SphereAngle

/-!
# The N=11 root: local minimality on the chart cube of radius 47/20000

`n11_root_basin` collects, for one and the same chart point `zstar`:

1. `zstar` is within `10⁻¹⁸` of the chart center; its configuration is on the unit
   sphere and stationary; its energy lies in `[40.596450508190605, 40.596450508190606]`.
2. **Chart cube.**  For every chart point `z` within `47/20000` of the chart center
   (the cube of Codex leaf 450),
   `E(configuration z) ≥ E(configuration zstar) + (3/1000) |z - zstar|²`.
3. **Transition interface.**  If a configuration `y`, after a relabelling `σ` and an
   orthogonal map `B`, equals `configuration z` for some `z` in that cube, then
   `E(y) ≥ E(configuration zstar)`, and equality forces `z = zstar`.
   (This is the shape of Codex's global-to-local transition test: it supplies
   `σ`, `B` and proves the existence of `z` cell by cell.)
4. **A fixed neighbourhood.**  Every sphere configuration pointwise within `1/2000`
   of the chart-center configuration has energy at least `E(configuration zstar)`.
5. The same for configurations that come within `1/2000` after a relabelling and an
   orthogonal map (rotation or reflection).
6. **Geodesic ball.**  Let `r` be any reference configuration of unit vectors pointwise
   within `δ0` of the chart-center configuration (for instance the center of another
   chart of the same root).  If, after a relabelling and an orthogonal map, each point
   of `y` makes an angle `β_i` with the corresponding point of `r`
   (`y_i · r_i = cos β_i`) and `Σ β_i² ≤ ρ²` with `ρ + δ0 ≤ 1/2000`, then
   `E(y) ≥ E(configuration zstar)`.  In a product-geodesic chart centered at `r` the
   chart radius is exactly such a `ρ`.

This is a local statement; it says nothing about configurations that are not
covered by item 3.  Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace ThomsonN11Stationarity
open ThomsonN11ChartData ThomsonN11ChartAdmissibility ThomsonNormalizedSphereChart

theorem n11_root_basin :
    ∃ zstar : Parameters,
      (∀ j, |zstar j - center j| ≤ 1 / 10 ^ 18)
      ∧ Thomson.OnUnitSphere (configuration zstar)
      ∧ Thomson.Stationary (configuration zstar)
      ∧ (40596450508190605 : ℝ) / 10 ^ 15 ≤ Thomson.energy (configuration zstar)
      ∧ Thomson.energy (configuration zstar) ≤ (40596450508190606 : ℝ) / 10 ^ 15
      ∧ (∀ z : Parameters, (∀ j, |z j - center j| ≤ 47 / 20000) →
          Thomson.energy (configuration zstar)
              + 3 / 1000 * ∑ j : Fin 19, (z j - zstar j) ^ 2
            ≤ Thomson.energy (configuration z))
      ∧ (∀ (y : Thomson.Configuration 11) (σ : Equiv.Perm (Fin 11))
            (B : Fin 3 → Fin 3 → ℝ) (z : Parameters),
          Thomson.ColumnsOrthonormal B →
          (∀ j, |z j - center j| ≤ 47 / 20000) →
          Thomson.rotate B (y ∘ σ) = configuration z →
          Thomson.energy (configuration zstar) ≤ Thomson.energy y
            ∧ (Thomson.energy y = Thomson.energy (configuration zstar) → z = zstar))
      ∧ (∀ y : Thomson.Configuration 11, Thomson.OnUnitSphere y →
          (∀ i, Thomson.sqDistance (y i) (configuration center i) ≤ (1 / 2000 : ℝ) ^ 2) →
          Thomson.energy (configuration zstar) ≤ Thomson.energy y)
      ∧ (∀ y : Thomson.Configuration 11, Thomson.OnUnitSphere y →
          ∀ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ), Thomson.ColumnsOrthonormal B →
          (∀ i, Thomson.sqDistance (Thomson.lin B (y (σ i))) (configuration center i)
            ≤ (1 / 2000 : ℝ) ^ 2) →
          Thomson.energy (configuration zstar) ≤ Thomson.energy y)
      ∧ (∀ (r y : Thomson.Configuration 11) (δ0 ρ : ℝ) (β : Fin 11 → ℝ)
            (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ),
          Thomson.OnUnitSphere r → Thomson.OnUnitSphere y → Thomson.ColumnsOrthonormal B →
          0 ≤ δ0 → 0 ≤ ρ → ρ + δ0 ≤ 1 / 2000 →
          (∀ i, Thomson.sqDistance (r i) (configuration center i) ≤ δ0 ^ 2) →
          (∀ i, (∑ k : Fin 3, Thomson.lin B (y (σ i)) k * r i k) = Real.cos (β i)) →
          ∑ i : Fin 11, (β i) ^ 2 ≤ ρ ^ 2 →
          Thomson.energy (configuration zstar) ≤ Thomson.energy y) := by
  obtain ⟨C, hz, hlo, hhi, hgrow⟩ := N11Root.outer_certificate
  have key : ∀ y : Thomson.Configuration 11, Thomson.OnUnitSphere y →
      (∀ i, Thomson.sqDistance (y i) (configuration center i) ≤ (1 / 2000 : ℝ) ^ 2) →
      Thomson.energy (configuration C.zstar) ≤ Thomson.energy y := by
    intro y hy hclose
    obtain ⟨A, hA, z, hzb, hrot⟩ := chart_coverage_wide y hy hclose
    have hzc : ∀ j, |z j - center j| ≤ 47 / 20000 :=
      fun j => le_trans (hzb j) (by norm_num)
    have hE : Thomson.energy y = Thomson.energy (configuration z) := by
      rw [← hrot, Thomson.energy_rotate A hA]
    have h := hgrow z hzc
    have hs : (0 : ℝ) ≤ ∑ j : Fin 19, (z j - C.zstar j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    rw [hE]
    linarith
  refine ⟨C.zstar, hz, C.root_admissible.1, C.root_stationary, hlo, hhi, hgrow, ?_, key, ?_, ?_⟩
  · intro y σ B z hB hzc hrot
    have hE : Thomson.energy y = Thomson.energy (configuration z) := by
      rw [← hrot, Thomson.energy_rotate B hB, Thomson.energy_reindex]
    have h := hgrow z hzc
    have hs : (0 : ℝ) ≤ ∑ j : Fin 19, (z j - C.zstar j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    constructor
    · rw [hE]
      linarith
    · intro heq
      rw [hE] at heq
      have hle : ∑ j : Fin 19, (z j - C.zstar j) ^ 2 ≤ 0 := by linarith
      have hzero : ∑ j : Fin 19, (z j - C.zstar j) ^ 2 = 0 := le_antisymm hle hs
      funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j (_ : j ∈ Finset.univ) => sq_nonneg (z j - C.zstar j))).mp hzero j
        (Finset.mem_univ j)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro y hy σ B hB hclose
    have hy' : Thomson.OnUnitSphere (Thomson.rotate B (y ∘ σ)) :=
      Thomson.onUnitSphere_rotate B hB (y ∘ σ) (fun i => hy (σ i))
    have h := key (Thomson.rotate B (y ∘ σ)) hy' hclose
    rw [Thomson.energy_rotate B hB, Thomson.energy_reindex] at h
    exact h
  · intro r y δ0 ρ β σ B hr hy hB hδ0 hρ0 hsum hrc hdot hβ
    have hy' : Thomson.OnUnitSphere (Thomson.rotate B (y ∘ σ)) :=
      Thomson.onUnitSphere_rotate B hB (y ∘ σ) (fun i => hy (σ i))
    have hclose : ∀ i, Thomson.sqDistance (Thomson.rotate B (y ∘ σ) i)
        (configuration center i) ≤ (1 / 2000 : ℝ) ^ 2 := by
      intro i
      have h1 : Thomson.sqDistance (Thomson.rotate B (y ∘ σ) i) (r i) ≤ ρ ^ 2 :=
        Thomson.pointwise_of_geodesic (Thomson.rotate B (y ∘ σ)) r hy' hr β ρ hdot hβ i
      have h2 := Thomson.sqDistance_triangle _ _ _ ρ δ0 hρ0 hδ0 h1 (hrc i)
      have h0 : 0 ≤ ρ + δ0 := add_nonneg hρ0 hδ0
      have h4 := mul_le_mul hsum hsum h0 (by norm_num : (0 : ℝ) ≤ 1 / 2000)
      have h3 : (ρ + δ0) ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by nlinarith [h4]
      exact le_trans h2 h3
    have h := key (Thomson.rotate B (y ∘ σ)) hy' hclose
    rw [Thomson.energy_rotate B hB, Thomson.energy_reindex] at h
    exact h

end ThomsonN11Stationarity

#print axioms ThomsonN11Stationarity.n11_root_basin
