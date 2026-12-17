import SidePrefixMetric


namespace Thomson.PackedShell.Stencil
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain BridgeMove
noncomputable section

/-- Only the 0.73155 interval is requested. Retain the old 0.740 normalized 
coordinates but use the actual radial bound in the projected quadratic form. -/
theorem prefix_wide_form {n : Fin 55} {A : EllMetric.Mat} (ha : EllMetric.validM (pick n) A)
    {r : ℝ} {v : Fin 19 → ℝ} (hr : 0 ≤ r) (hu : r ≤ 14631/20000) (hv : lengthSq v = 1) :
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


theorem wideScope {n : Fin 55} {A : EllMetric.Mat} (ha : EllMetric.validM (pick n) A)
    (r : ℝ) (v : Fin 19 → ℝ) (hr : 0 ≤ r) (hu : r ≤ 14631/20000) (hv : lengthSq v = 1)
    (hc : Cap (N11Shell.shellChart r v) (5668513/10000000))
    (hs : (∑ i, (r*v i)^2) ≤ (Horizon.H 24830280)^2) :
    region (pick n) A (fun i => project (pick n) (fun j => r*v j) i / Horizon.H 24830280) := by
  exact ⟨prefix_wide_form ha hr hu hv, (Tilt.scope ha (by decide : 0 < (24830280:ℕ))
    (by norm_num : (14631/20000:ℝ) ≤ 1) (by norm_num [Horizon.H]) r v hr hu hv hc hs).2⟩
end Near
end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.prefix_wide_form

#print axioms Thomson.PackedShell.Stencil.Near.wideScope
