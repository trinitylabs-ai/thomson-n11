import SideJetCap

namespace Thomson.PackedShell.Stencil
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section

/-- Only the 0.73154 interval is requested. Retain the old 0.740 normalized 
coordinates but use the actual radial bound in the projected quadratic form. -/
theorem prefix_form {n : Fin 55} {A : EllMetric.Mat} (ha : EllMetric.validM (pick n) A)
    {r : ℝ} {v : Fin 19 → ℝ} (hr : 0 ≤ r) (hu : r ≤ 36577/50000) (hv : lengthSq v = 1) :
    EllMetric.form A (fun i => project (pick n) (fun j => r*v j) i / Horizon.H 24830280) ≤ (4003/4096:ℝ) := by
  let b := Horizon.H 24830280
  have hpos : 0 < b := by norm_num [b,Horizon.H]
  let y := fun j => r*v j
  have he : EllMetric.form A (fun i => project (pick n) y i / b) =
      EllMetric.form A (project (pick n) y) / b^2 := by
    unfold EllMetric.form
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < b^2)).mpr
  refine (EllMetric.dominated (valid_pick n) ha _).trans ((minimal (valid_pick n) y).trans ?_)
  change lengthSq (fun j => r*v j) ≤ _
  rw [radial_sq hv]
  exact (pow_le_pow_left₀ hr hu 2).trans (by norm_num [b,Horizon.H])

namespace Near
def region (p : Entry) (A : EllMetric.Mat) (u : Fin 4 → ℝ) : Prop :=
  EllMetric.form A u ≤ 4003/4096 ∧
    dotMinorant p (Horizon.H 24830280) (fun i => u i * Horizon.H 24830280) ≤ 5669/10000

theorem nonneg (p : Entry) {A : EllMetric.Mat} (u : Fin 4 → ℝ) (hu : region p A u) :
    0 ≤ Q p (Tilt.bank 24830280) (fun i => u i * radius) :=
  Tilt.nonneg p (A:=A) (by decide : 0 < (24830280:ℕ)) u ⟨hu.1.trans (by norm_num),hu.2⟩

theorem scope {n : Fin 55} {A : EllMetric.Mat} (ha : EllMetric.validM (pick n) A)
    (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ 36577/50000) (hv : lengthSq v = 1)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Horizon.H 24830280)^2) :
    region (pick n) A (fun i => project (pick n) (fun j => r*v j) i / Horizon.H 24830280) := by
  exact ⟨prefix_form ha hr hu hv, (Tilt.scope ha (by decide : 0 < (24830280:ℕ))
    (by norm_num : (36577/50000:ℝ) ≤ 1) (by norm_num [Horizon.H]) r v hr hu hv hc hs).2⟩
end Near
end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.prefix_form
#print axioms Thomson.PackedShell.Stencil.Near.nonneg
#print axioms Thomson.PackedShell.Stencil.Near.scope
