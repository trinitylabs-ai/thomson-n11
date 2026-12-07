import GlobalAssembly
import N11RootTheorem

/-!
# The global statement for the contract's root z*

Draft by Claude, 2026-12-05 12:10 PST.  NOT YET COMPILED.  No `sorry`, no `axiom`, no `native_decide`.

`docs/n11/GLOBAL_PROOF_CONTRACT.md` names the candidate as *the unique* root of the chart gradient in the
cube of radius 10^-18 (`N11Root.cube N11Root.rT`).  `GlobalAssembly.global_from_external` concludes that
*some* gradient root in that cube is a global minimum.  `N11Root.root_exists` drops the uniqueness part
of `ThomsonBoxRoot.closedCube_unique_root`; `root_existsUnique` below keeps it (same proof, same inputs),
so the two statements name the same configuration.  Nothing new is assumed: the hypotheses of the final
theorem are exactly those of `global_from_external`.
-/

set_option maxRecDepth 100000

namespace N11Root
open IJet ThomsonN11ChartData ThomsonN11Stationarity

noncomputable section

/-- `root_exists` with its uniqueness kept: one gradient root in the cube of radius 10^-18. -/
theorem root_existsUnique :
    ∃! zs : Parameters, zs ∈ cube rT ∧ gradMap E zs = 0 := by
  have hLip := newton_lipschitz E Rm ThomsonN11ChartData.center rT Khalf
    (fun z hz => E_exact_tiny hz)
    (fun z hz i => by rw [Khalf_coe]; exact contraction_row hz i)
  have heta : (0 : ℝ) ≤ (etaFix : ℝ) / (S : ℝ) := by norm_num [etaFix, S]
  have hshift : ‖matCLM Rm (gradMap E ThomsonN11ChartData.center)‖
      ≤ (etaFix : ℝ) / (S : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg heta).mpr (fun i => ?_)
    rw [Real.norm_eq_abs, matCLM_apply]
    have h : |∑ j ∈ Finset.range 19,
        matR Rinv i j * E.g (ext ThomsonN11ChartData.center) j| ≤ (etaFix : ℝ) / (S : ℝ) :=
      shift_sound shift_ok (E.g (ext ThomsonN11ChartData.center))
        (fun j hj => grad_mem centerOK hj) i.val i.isLt
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => matR Rinv i j * E.g (ext ThomsonN11ChartData.center) j) 19] at h
    exact h
  have hbudget : (etaFix : ℝ) / (S : ℝ) + (Khalf : ℝ) * rT ≤ rT := by
    rw [Khalf_coe]
    norm_num [etaFix, S, rT]
  exact ThomsonBoxRoot.closedCube_unique_root (gradMap E) (matCLM Rm)
    Rm_injective ThomsonN11ChartData.center rT _ Khalf rT_nonneg Khalf_lt hLip hshift hbudget

/-- Two gradient roots in the cube of radius 10^-18 are equal. -/
theorem root_eq {z w : Parameters} (hz : z ∈ cube rT) (hgz : ∀ i : Fin 19, E.g (ext z) i = 0)
    (hw : w ∈ cube rT) (hgw : ∀ i : Fin 19, E.g (ext w) i = 0) : z = w := by
  have gz : gradMap E z = 0 := by
    funext i
    exact hgz i
  have gw : gradMap E w = 0 := by
    funext i
    exact hgw i
  exact root_existsUnique.unique ⟨hz, gz⟩ ⟨hw, gw⟩

end
end N11Root

namespace Thomson.DelaunayHandoff.Assembly
open ThomsonN11ChartData ThomsonN11Stationarity

noncomputable section

/-- The contract's statement.  Under the same named hypotheses as `global_from_external`:
there is exactly one gradient root of the chart energy in the cube of radius 10^-18, and every such
root (hence the contract's z*) is a global minimum of the Coulomb energy of eleven distinct unit vectors. -/
theorem global_for_unique_root (bands : RootCover.ExternalBands) {Triangulates : _}
    (inputs : ExteriorInputs Triangulates) :
    (∃! z : Parameters, z ∈ N11Root.cube N11Root.rT ∧ ∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) ∧
    ∀ z : Parameters, z ∈ N11Root.cube N11Root.rT → (∀ i : Fin 19, N11Root.E.g (IJet.ext z) i = 0) →
      IsGlobalMinimum (configuration z) := by
  obtain ⟨z0, w, hmin⟩ := global_from_external bands inputs
  refine ⟨⟨z0, ⟨w.tiny, w.gradient⟩, fun y hy => N11Root.root_eq hy.1 hy.2 w.tiny w.gradient⟩, ?_⟩
  intro z hz hg
  rw [N11Root.root_eq hz hg w.tiny w.gradient]
  exact hmin

end
end Thomson.DelaunayHandoff.Assembly

#print axioms N11Root.root_existsUnique
#print axioms N11Root.root_eq
#print axioms Thomson.DelaunayHandoff.Assembly.global_for_unique_root
