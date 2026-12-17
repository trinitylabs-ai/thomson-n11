import SideRegional
import SideElS54
namespace Thomson.PackedShell.Weight.E54
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option maxHeartbeats 18000000
set_option maxRecDepth 26000
def domain (z : Fin 4 → ℝ) : Prop := EllMetric.form matrix z ≤ 4003/4096
theorem compared : EllMetric.validM (pick 54) matrix := by decide +kernel
theorem eval (e : Entry) (z : Fin 4 → ℝ) :
    Stencil.Q e source (fun i => z i * Stencil.radius) =
      localNorm z ^ 3 * (4003/4096 - EllMetric.form matrix z) := by
  have z00 : matrix 0 0 = (4876:ℤ) := by decide
  have z01 : matrix 0 1 = (-7:ℤ) := by decide
  have z02 : matrix 0 2 = (-781:ℤ) := by decide
  have z03 : matrix 0 3 = (-12:ℤ) := by decide
  have z10 : matrix 1 0 = (-7:ℤ) := by decide
  have z11 : matrix 1 1 = (4748:ℤ) := by decide
  have z12 : matrix 1 2 = (7:ℤ) := by decide
  have z13 : matrix 1 3 = (275:ℤ) := by decide
  have z20 : matrix 2 0 = (-781:ℤ) := by decide
  have z21 : matrix 2 1 = (7:ℤ) := by decide
  have z22 : matrix 2 2 = (4876:ℤ) := by decide
  have z23 : matrix 2 3 = (12:ℤ) := by decide
  have z30 : matrix 3 0 = (-12:ℤ) := by decide
  have z31 : matrix 3 1 = (275:ℤ) := by decide
  have z32 : matrix 3 2 = (12:ℤ) := by decide
  have z33 : matrix 3 3 = (4758:ℤ) := by decide
  norm_num [Stencil.Q,source,source6,source8,Stencil.treeValue,Stencil.value,
    Stencil.top,Stencil.bot,Stencil.radius,EllMetric.form,localNorm,Fin.sum_univ_four,z00,z01,z02,z03,z10,z11,z12,z13,z20,z21,z22,z23,z30,z31,z32,z33] <;> ring
theorem nonneg (e : Entry) (z : Fin 4 → ℝ) (hz : domain z) :
    0 ≤ Stencil.Q e source (fun i => z i * Stencil.radius) := by
  rw [eval]
  exact mul_nonneg (pow_nonneg (by unfold localNorm; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)) 3) (sub_nonneg.mpr hz)
end
end Thomson.PackedShell.Weight.E54
#print axioms Thomson.PackedShell.Weight.E54.compared
#print axioms Thomson.PackedShell.Weight.E54.nonneg
