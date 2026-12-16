import GlobalGeometry
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Physical four-site determinant ideal. Ordering of the injections and
choice of the signed multiplier are unrestricted. The action by the
permutation sign implements the 24 terms in the integer kernel generator. -/
namespace Thomson.PairModel
noncomputable section

abbrev FourSites := Fin 4 → Fin 11
def matrix4 (p : Configuration 11) (u : FourSites) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => dot (p (u i)) (p (u j))

theorem gram4_zero (p : Configuration 11) (u : FourSites) : (matrix4 p u).det = 0 := by
  let a : Matrix (Fin 4) (Fin 3) ℝ := Matrix.of fun i => p (u i)
  have he : matrix4 p u = a * a.transpose := by
    ext i j
    simp only [matrix4, Matrix.of_apply, dot, Matrix.mul_apply, Matrix.transpose_apply, a]
  have hr : (matrix4 p u).rank ≤ 3 := by
    rw [he]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width a)
  by_contra hz
  have hu : IsUnit (matrix4 p u) := (matrix4 p u).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hz)
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin] at hr
  exact (by decide : ¬ (4:ℕ) ≤ 3) hr

def detEdge (p : Configuration 11) (u : FourSites) (i j : Fin 4) : ℝ :=
  if i = j then 1 else dot (p (u i)) (p (u j))

def detPoly (p : Configuration 11) (u : FourSites) : ℝ :=
  ∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ • ∏ i : Fin 4, detEdge p u i (σ i)

theorem detPoly_zero {p : Configuration 11} (hs : OnUnitSphere p) (u : FourSites) :
    detPoly p u = 0 := by
  have h (i j : Fin 4) : detEdge p u i j = matrix4 p u j i := by
    unfold detEdge
    split
    · rename_i h
      subst j
      simpa only [matrix4, Matrix.of_apply, dot, ← sq] using (hs (u i)).symm
    · exact dot_comm _ _
  simp only [detPoly, h, ← Matrix.det_apply, gram4_zero]

theorem det_ideal {ι : Type*} {p : Configuration 11} (hs : OnUnitSphere p)
    (s : Finset ι) (u : ι → FourSites) (multiplier : ι → ℝ) (d : ℝ) :
    (∑ k ∈ s, multiplier k * detPoly p (u k)) / d = 0 := by
  simp [detPoly_zero hs]

end
end Thomson.PairModel
#print axioms Thomson.PairModel.det_ideal
