import ShellPhysicalKLCAggregate
import ShellPhysicalKLStencilCoef
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7400000
set_option maxRecDepth 12000
#time theorem homogeneous0 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet0 =
      deriv e y 0 / 1 - 1 := by
  unfold Domain.deriv
  rw [coeff0]
  norm_num [jet0,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring

#time theorem homogeneous1 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet1 =
      deriv e y 1 / 1  := by
  unfold Domain.deriv
  rw [coeff1]
  norm_num [jet1,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring

#time theorem homogeneous2 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet2 =
      deriv e y 2 / 2  := by
  unfold Domain.deriv
  rw [coeff2]
  norm_num [jet2,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring

#time theorem homogeneous3 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet3 =
      deriv e y 3 / 6  := by
  unfold Domain.deriv
  rw [coeff3]
  norm_num [jet3,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring

#time theorem homogeneous4 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet4 =
      deriv e y 4 / 24  := by
  unfold Domain.deriv
  rw [coeff4]
  norm_num [jet4,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring

#time theorem homogeneous5 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet5 =
      deriv e y 5 / 120  := by
  unfold Domain.deriv
  rw [coeff5]
  norm_num [jet5,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring
end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.homogeneous5
namespace Thomson.PackedShell.Stencil
open Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7400000
set_option maxRecDepth 12000
#time theorem homogeneous6 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet6 =
      deriv e y 6 / 720  := by
  unfold Domain.deriv
  rw [coeff6]
  norm_num [jet6,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring

#time theorem homogeneous7 (e : Entry) (y : Fin 4 → ℝ) :
    treeValue (cosine e) (sine e) (Real.sqrt 2) y jet7 =
      deriv e y 7 / 5040  := by
  unfold Domain.deriv
  rw [coeff7]
  norm_num [jet7,treeValue,value,normL,normR,localNorm,Fin.sum_univ_four] <;> ring
end
end Thomson.PackedShell.Stencil
#print axioms Thomson.PackedShell.Stencil.homogeneous7
