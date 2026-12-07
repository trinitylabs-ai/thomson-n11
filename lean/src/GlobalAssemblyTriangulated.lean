import RootUnique
import census_bridge.triangulation.Integration

/-!
# Adapter: Plugging Kernel-Verified Track A + Track B into `GlobalAssembly` / `RootUnique`

Eliminates both `triangulate` (Track B: convex-hull triangulation including coplanar
degenerate facets) and `catalog` (Track A: 1,249-map N=11 catalog completeness) from
`Assembly.ExteriorInputs`, leaving only the four external exact receipt hypotheses
(`caps`, `ceilings`, `degree`, `graphs`) plus `RootCover.ExternalBands`.

No existing file in `lean_shell_20261204/` or `census_bridge/` is modified.
-/

namespace Thomson.DelaunayHandoff.Assembly

open ThreePhysicalGraphs BoundaryRegistration FaceRelabel CatalogDegreeTable
open SphereTriang
open ThomsonN11ChartData ThomsonN11Stationarity N11ArchiveKernel

/-- Exterior inputs with `triangulate` (Track B) and `catalog` (Track A) discharged
by Lean 4 kernel proofs. Only the four external exact receipt hypotheses remain. -/
structure ExteriorReceipts : Prop where
  /-- external exact pair-cap price table (`cap/CAP_STATIONARY_CHAIN.json`) -/
  caps : CapChain.PhysicalPrices comparisonU
  /-- external exact covering-radius rows (`ceiling/…`) -/
  ceilings : CoveringRadius.PhysicalRows comparisonU
  /-- the triangulation has maximal degree at most six (external degree certificates) -/
  degree : ∀ p fs, Competitive p → ¬ WithinRadius (37 / 50) p →
    Triangulates p fs → BoundaryMesh p fs → ∀ i, (neighbors fs i).card ≤ 6
  /-- the 44 graph cells contain no competitive exterior configuration (external exact) -/
  graphs : ∀ g ∈ degreeSixIds.toFinset, ∀ p, Competitive p → ¬ WithinRadius (37 / 50) p →
    Registered.Cell g p → False

/-- Lift the 4-field `ExteriorReceipts` to the full 6-field `ExteriorInputs Triangulates`
by supplying Track B (`hull_triangulates_competitive`) and Track A (`catalog_complete`). -/
theorem ExteriorReceipts.toExteriorInputs (r : ExteriorReceipts) :
    ExteriorInputs Triangulates where
  caps := r.caps
  ceilings := r.ceilings
  triangulate := fun p hc _ => TrackB.hull_triangulates_competitive r.caps r.ceilings p hc
  degree := r.degree
  catalog := fun p fs _ _ htri _ => catalog_complete p fs htri
  graphs := r.graphs

noncomputable section

/-- `GlobalAssembly.global_from_external` with `triangulate` and `catalog` discharged
inside the Lean 4 kernel. -/
theorem global_from_receipts (bands : RootCover.ExternalBands) (ext : ExteriorReceipts) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) :=
  global_from_external bands ext.toExteriorInputs

/-- `RootUnique.global_for_unique_root` (contract form with `∃! z`) with `triangulate`
and `catalog` discharged inside the Lean 4 kernel. -/
theorem global_for_unique_root_from_receipts
    (bands : RootCover.ExternalBands) (ext : ExteriorReceipts) :
    (∃! z, z ∈ N11Root.cube N11Root.rT ∧ ∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) ∧
    ∀ z, z ∈ N11Root.cube N11Root.rT → (∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) →
      IsGlobalMinimum (configuration z) :=
  global_for_unique_root bands ext.toExteriorInputs

/-! ### Global Uniqueness Up to `O(3) × S₁₁` Isometry -/

private def matMul3 (A B : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j => ∑ k : Fin 3, A i k * B k j

private theorem lin_matMul3 (A B : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    lin (matMul3 A B) x = lin A (lin B x) := by
  funext i
  simp only [lin, matMul3, Fin.sum_univ_three]
  ring

private theorem columnsOrthonormal_matMul3 {A B : Fin 3 → Fin 3 → ℝ}
    (hA : ColumnsOrthonormal A) (hB : ColumnsOrthonormal B) :
    ColumnsOrthonormal (matMul3 A B) := by
  intro l m
  have h00 : A 0 0 * A 0 0 + A 1 0 * A 1 0 + A 2 0 * A 2 0 = 1 := by
    have h := hA 0 0; rw [Fin.sum_univ_three, if_pos rfl] at h; exact h
  have h11 : A 0 1 * A 0 1 + A 1 1 * A 1 1 + A 2 1 * A 2 1 = 1 := by
    have h := hA 1 1; rw [Fin.sum_univ_three, if_pos rfl] at h; exact h
  have h22 : A 0 2 * A 0 2 + A 1 2 * A 1 2 + A 2 2 * A 2 2 = 1 := by
    have h := hA 2 2; rw [Fin.sum_univ_three, if_pos rfl] at h; exact h
  have h01 : A 0 0 * A 0 1 + A 1 0 * A 1 1 + A 2 0 * A 2 1 = 0 := by
    have h := hA 0 1; rw [Fin.sum_univ_three, if_neg (by decide)] at h; exact h
  have h02 : A 0 0 * A 0 2 + A 1 0 * A 1 2 + A 2 0 * A 2 2 = 0 := by
    have h := hA 0 2; rw [Fin.sum_univ_three, if_neg (by decide)] at h; exact h
  have h12 : A 0 1 * A 0 2 + A 1 1 * A 1 2 + A 2 1 * A 2 2 = 0 := by
    have h := hA 1 2; rw [Fin.sum_univ_three, if_neg (by decide)] at h; exact h
  have hblm := hB l m
  rw [Fin.sum_univ_three] at hblm ⊢
  simp only [matMul3, Fin.sum_univ_three]
  linear_combination hblm
    + (B 0 l * B 0 m) * h00 + (B 1 l * B 1 m) * h11 + (B 2 l * B 2 m) * h22
    + (B 0 l * B 1 m + B 1 l * B 0 m) * h01
    + (B 0 l * B 2 m + B 2 l * B 0 m) * h02
    + (B 1 l * B 2 m + B 2 l * B 1 m) * h12

/-- Every unit-sphere configuration in `PhysicalCore` aligns via an orthogonal map in `O(3)`
and a vertex permutation in `S₁₁` to `configuration z` inside the outer chart cube
`|z_j - center_j| ≤ 47 / 20000`. -/
theorem physicalCore_chart_registration {p : Configuration 11}
    (hp : OnUnitSphere p) (hcore : PhysicalCore p) :
    ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ) (z : Parameters),
      ColumnsOrthonormal B ∧
      (∀ j, |z j - center j| ≤ 47 / 20000) ∧
      rotate B (p ∘ σ) = configuration z := by
  obtain ⟨σ1, B1, hB1, hs⟩ := angle_to_chord hp (registeredAngle_of_inf hp hcore)
  let y1 := rotate B1 (p ∘ σ1)
  have hy1 : OnUnitSphere y1 := onUnitSphere_rotate B1 hB1 (p ∘ σ1) (fun i => hp (σ1 i))
  have each (j : Fin 11) : sqDistance (y1 j) (corrected j) ≤ physicalCoreRadius ^ 2 := by
    have nonneg (i : Fin 11) : 0 ≤ sqDistance (y1 i) (corrected i) :=
      Finset.sum_nonneg (fun k _ => sq_nonneg (y1 i k - corrected i k))
    exact (Finset.single_le_sum (fun i _ => nonneg i) (Finset.mem_univ j)).trans hs
  have near (j : Fin 11) :
      sqDistance (y1 j) (N11Shell.P j) ≤ (physicalCoreRadius + 1 / 10 ^ 15) ^ 2 :=
    sqDistance_triangle _ _ _ physicalCoreRadius (1 / 10 ^ 15)
      (by norm_num [physicalCoreRadius]) (by norm_num) (each j) (corrected_close j)
  let y2 := rotate N11Shell.alignB (y1 ∘ N11Shell.alignPerm)
  have hy2 : OnUnitSphere y2 :=
    onUnitSphere_rotate N11Shell.alignB N11Shell.alignB_orth (y1 ∘ N11Shell.alignPerm)
      (fun i => hy1 (N11Shell.alignPerm i))
  have hclose : ∀ i, sqDistance (y2 i) (configuration center i) ≤ (1 / 2000 : ℝ) ^ 2 := by
    intro i
    have hor := sqDistance_lin N11Shell.alignB N11Shell.alignB_orth
      (y1 (N11Shell.alignPerm i)) (N11Shell.P (N11Shell.alignPerm i))
    have hal : sqDistance (lin N11Shell.alignB (y1 (N11Shell.alignPerm i))) (N11Shell.refCfg i)
        ≤ (physicalCoreRadius + 1 / 10 ^ 15) ^ 2 := by
      simpa only [N11Shell.refCfg, hor] using near (N11Shell.alignPerm i)
    have ht' := sqDistance_triangle _ _ _ (physicalCoreRadius + 1 / 10 ^ 15) (1 / 10 ^ 6)
      (by norm_num [physicalCoreRadius]) (by norm_num) hal (N11Shell.ref_close i)
    have hsmall : physicalCoreRadius + 1 / 10 ^ 15 + 1 / 10 ^ 6 ≤ 1 / 2000 := by
      norm_num [physicalCoreRadius]
    exact ht'.trans (pow_le_pow_left₀ (by norm_num [physicalCoreRadius]) hsmall 2)
  obtain ⟨A, hA, z, hzb, hrot⟩ := chart_coverage_wide y2 hy2 hclose
  refine ⟨N11Shell.alignPerm.trans σ1, matMul3 A (matMul3 N11Shell.alignB B1), z,
    columnsOrthonormal_matMul3 hA (columnsOrthonormal_matMul3 N11Shell.alignB_orth hB1),
    fun j => le_trans (hzb j) (by norm_num), ?_⟩
  rw [← hrot]
  funext i
  show lin (matMul3 A (matMul3 N11Shell.alignB B1)) (p (σ1 (N11Shell.alignPerm i))) =
    lin A (lin N11Shell.alignB (lin B1 (p (σ1 (N11Shell.alignPerm i)))))
  rw [lin_matMul3, lin_matMul3]

/-- Global optimality and global uniqueness up to `O(3)` orthogonal transformation and
vertex relabeling, proved inside the Lean 4 kernel from the same external receipt hypotheses. -/
theorem global_unique_from_receipts
    (bands : RootCover.ExternalBands) (ext : ExteriorReceipts) :
    ∃ z : Parameters, PhysicalRootFacts z ∧ IsGlobalMinimum (configuration z) ∧
      ∀ p : Configuration 11, IsGlobalMinimum p →
        ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ),
          ColumnsOrthonormal B ∧ rotate B (p ∘ σ) = configuration z := by
  obtain ⟨z0, w, hmin0⟩ := global_from_receipts bands ext
  refine ⟨z0, w, hmin0, ?_⟩
  intro p hpmin
  obtain ⟨hps, hpn, hple⟩ := hpmin
  obtain ⟨_, _, h0le⟩ := hmin0
  have hEeq : energy p = energy (configuration z0) :=
    le_antisymm (hple (configuration z0) w.sphere w.separated) (h0le p hps hpn)
  have hEltU : energy p < comparisonU := by
    have hhi := w.energy_upper
    have hU : (40596450508190606 : ℝ) / 10 ^ 15 < comparisonU := by norm_num [comparisonU]
    linarith
  have hpst : Stationary p := minimizer_stationary p hps hpn hple
  have hcomp : Competitive p := ⟨hps, hpn, hpst, hEltU.le⟩
  have hcore : PhysicalCore p := by
    have hnotOut : ¬ Outside (WithinRadius (37 / 50)) p :=
      outside_excluded ext.toExteriorInputs p hcomp
    have hcov : PhysicalCore p ∨ WithinRadius (37 / 50) p := by
      by_contra h
      exact hnotOut h
    by_cases hc : PhysicalCore p
    · exact hc
    · have hann : InnerAnnulus (WithinRadius (37 / 50)) p := ⟨hc, hcov.resolve_left hc⟩
      have hgeU : comparisonU ≤ energy p := RootCover.annulus bands p hcomp hann
      linarith
  obtain ⟨σ, B, z, hB, hzc, hrot⟩ := physicalCore_chart_registration hps hcore
  have hEz0 : energy (configuration z) = energy (configuration z0) := by
    have hEz : energy p = energy (configuration z) := by
      rw [← hrot, energy_rotate B hB, energy_reindex]
    exact hEz.symm.trans hEeq
  rw [N11Root.energy_eq, N11Root.energy_eq] at hEz0
  change N11Root.E.v (IJet.ext z) = N11Root.E.v (IJet.ext z0) at hEz0
  have hgrow : N11Root.E.v (IJet.ext z0) + N11Root.kO * ∑ j : Fin 19, (z j - z0 j) ^ 2
      ≤ N11Root.E.v (IJet.ext z) :=
    N11Root.outer_growth w.tiny w.gradient (z := z) hzc
  rw [hEz0] at hgrow
  have hkO : (0 : ℝ) < N11Root.kO := N11Root.kO_facts.2.1
  have hs_nonneg : (0 : ℝ) ≤ ∑ j : Fin 19, (z j - z0 j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hs_zero : ∑ j : Fin 19, (z j - z0 j) ^ 2 = 0 := by
    nlinarith
  have hz_eq : z = z0 := by
    funext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => sq_nonneg (z j - z0 j))).mp hs_zero j
      (Finset.mem_univ j)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)
  refine ⟨σ, B, hB, ?_⟩
  rw [hrot, hz_eq]

/-- Contract form combining unique isolation (`∃! z`) in the `10⁻¹⁸` chart cube,
global optimality of `configuration z`, and global uniqueness of `configuration z`
among all global minimizers on `(S²)¹¹` up to `O(3) × S₁₁`. -/
theorem global_unique_for_unique_root_from_receipts
    (bands : RootCover.ExternalBands) (ext : ExteriorReceipts) :
    (∃! z, z ∈ N11Root.cube N11Root.rT ∧ ∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) ∧
    ∀ z, z ∈ N11Root.cube N11Root.rT → (∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) →
      IsGlobalMinimum (configuration z) ∧
      ∀ p : Configuration 11, IsGlobalMinimum p →
        ∃ (σ : Equiv.Perm (Fin 11)) (B : Fin 3 → Fin 3 → ℝ),
          ColumnsOrthonormal B ∧ rotate B (p ∘ σ) = configuration z := by
  obtain ⟨z0, w, hmin0, huniq0⟩ := global_unique_from_receipts bands ext
  refine ⟨⟨z0, ⟨w.tiny, w.gradient⟩, fun y hy => N11Root.root_eq hy.1 hy.2 w.tiny w.gradient⟩, ?_⟩
  intro z hz hg
  rw [N11Root.root_eq hz hg w.tiny w.gradient]
  exact ⟨hmin0, huniq0⟩

end

end Thomson.DelaunayHandoff.Assembly

#print axioms Thomson.DelaunayHandoff.Assembly.ExteriorReceipts.toExteriorInputs
#print axioms Thomson.DelaunayHandoff.Assembly.global_from_receipts
#print axioms Thomson.DelaunayHandoff.Assembly.global_for_unique_root_from_receipts
#print axioms Thomson.DelaunayHandoff.Assembly.physicalCore_chart_registration
#print axioms Thomson.DelaunayHandoff.Assembly.global_unique_from_receipts
#print axioms Thomson.DelaunayHandoff.Assembly.global_unique_for_unique_root_from_receipts
