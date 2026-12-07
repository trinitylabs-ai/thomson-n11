import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import BoxRootSoundness
import IntervalJetSoundE

/-!
# From exact line derivatives to a unique critical point (Banach step)

Generic analysis, no data.  `E : SJ` is a function of `N` real variables with
its derivative tensors; `ext z` extends a vector `z : Fin N → ℝ` by zero.

If `E` is exact along lines on a closed cube, the preconditioned gradient map
`z ↦ z - R ∇E(z)` contracts the cube (row sums of `1 - R Hess` at most
`K < 1`) and moves the center by at most `eta` with `eta + K r ≤ r`, then the
cube contains a unique point with `∇E = 0`
(Codex's `ThomsonBoxRoot.closedCube_unique_root`).

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

noncomputable section
open Finset

/-- Extension of a vector by zero. -/
def ext {N : ℕ} (z : Fin N → ℝ) : ℕ → ℝ := fun k => if h : k < N then z ⟨k, h⟩ else 0

theorem ext_apply {N : ℕ} (z : Fin N → ℝ) (i : Fin N) : ext z i = z i := by
  simp [ext, i.isLt]

theorem ext_line {N : ℕ} (z u : Fin N → ℝ) (s : ℝ) :
    ext (z + s • u) = ext z + s • ext u := by
  funext k
  by_cases h : k < N
  · simp [ext, h]
  · simp [ext, h]

theorem sum_range_ext {N : ℕ} (f : ℕ → ℝ) (u : Fin N → ℝ) :
    ∑ i ∈ range N, f i * ext u i = ∑ i : Fin N, f i * u i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f i * ext u i) N]
  exact Finset.sum_congr rfl (fun i _ => by rw [ext_apply])

/-- Derivative along the line `s ↦ x + s u` at an arbitrary parameter `s0`,
from the derivative at `0` of the line through `x + s0 u`. -/
theorem shift_deriv {N : ℕ} {G : (ℕ → ℝ) → ℝ} (x u : Fin N → ℝ) (s0 d : ℝ)
    (h : HasDerivAt (fun s : ℝ => G (ext (x + s0 • u) + s • ext u)) d 0) :
    HasDerivAt (fun s : ℝ => G (ext (x + s • u))) d s0 := by
  have hin : HasDerivAt (fun s : ℝ => s - s0) 1 s0 := by
    simpa using (hasDerivAt_id' s0).sub_const s0
  have key : ∀ inner : ℝ → ℝ, HasDerivAt inner 1 s0 → inner s0 = 0 →
      HasDerivAt (fun s : ℝ => G (ext (x + s0 • u) + inner s • ext u)) d s0 := by
    intro inner hinner h0
    have h' : HasDerivAt (fun s : ℝ => G (ext (x + s0 • u) + s • ext u)) d (inner s0) := by
      rw [h0]
      exact h
    have hc := HasDerivAt.comp s0 h' hinner
    simpa [Function.comp] using hc
  have h1 := key (fun s : ℝ => s - s0) hin (by simp)
  have hfun : (fun s : ℝ => G (ext (x + s • u)))
      = fun s : ℝ => G (ext (x + s0 • u) + (s - s0) • ext u) := by
    funext s
    congr 1
    rw [ext_line, ext_line]
    funext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]
  exact h1

theorem cube_segment {N : ℕ} {c x y : Fin N → ℝ} {r s : ℝ}
    (hx : x ∈ ThomsonBoxRoot.closedCube c r) (hy : y ∈ ThomsonBoxRoot.closedCube c r)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : y + s • (x - y) ∈ ThomsonBoxRoot.closedCube c r := by
  intro i
  have h1 := abs_le.mp (hx i)
  have h2 := abs_le.mp (hy i)
  have a1 := mul_le_mul_of_nonneg_left h1.1 hs0
  have a2 := mul_le_mul_of_nonneg_left h1.2 hs0
  have b1 := mul_le_mul_of_nonneg_left h2.1 (sub_nonneg.mpr hs1)
  have b2 := mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.mpr hs1)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [abs_le]
  constructor <;> nlinarith

/-- The gradient map on `Fin N → ℝ`. -/
def gradMap {N : ℕ} (E : SJ) (z : Fin N → ℝ) : Fin N → ℝ := fun i => E.g (ext z) i

/-- A matrix as a continuous linear map. -/
def matCLM {N : ℕ} (Rm : Matrix (Fin N) (Fin N) ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' Rm)

theorem matCLM_apply {N : ℕ} (Rm : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (i : Fin N) :
    matCLM Rm v i = ∑ k : Fin N, Rm i k * v k := by
  simp [matCLM, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

/-- Algebra: `u_i - Σ_k R_ik Σ_j H_kj u_j = Σ_j (δ_ij - Σ_k R_ik H_kj) u_j`. -/
theorem newton_row_identity {N : ℕ} (Rm : Matrix (Fin N) (Fin N) ℝ) (H : ℕ → ℕ → ℝ)
    (u : Fin N → ℝ) (i : Fin N) :
    u i - ∑ k : Fin N, Rm i k * ∑ j : Fin N, H k j * u j
      = ∑ j : Fin N, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin N, Rm i k * H k j) * u j := by
  have h1 : ∑ j : Fin N, (if i = j then (1 : ℝ) else 0) * u j = u i := by
    simp
  have h2 : ∑ k : Fin N, Rm i k * ∑ j : Fin N, H k j * u j
      = ∑ j : Fin N, (∑ k : Fin N, Rm i k * H k j) * u j := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))
  rw [h2, ← h1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

theorem newton_row_bound {N : ℕ} (Rm : Matrix (Fin N) (Fin N) ℝ) (H : ℕ → ℕ → ℝ)
    (u : Fin N → ℝ) (i : Fin N) (K : ℝ)
    (hrow : ∑ j : Fin N, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin N, Rm i k * H k j| ≤ K) :
    |u i - ∑ k : Fin N, Rm i k * ∑ j : Fin N, H k j * u j| ≤ K * ‖u‖ := by
  rw [newton_row_identity]
  calc |∑ j : Fin N, ((if i = j then (1 : ℝ) else 0) - ∑ k : Fin N, Rm i k * H k j) * u j|
      ≤ ∑ j : Fin N, |((if i = j then (1 : ℝ) else 0) - ∑ k : Fin N, Rm i k * H k j) * u j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin N, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin N, Rm i k * H k j| * ‖u‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u j) (abs_nonneg _)
    _ = (∑ j : Fin N, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin N, Rm i k * H k j|) * ‖u‖ := by
        rw [Finset.sum_mul]
    _ ≤ K * ‖u‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg u)

/-- The preconditioned gradient map is `K`-Lipschitz on the cube. -/
theorem newton_lipschitz {N : ℕ} (E : SJ) (Rm : Matrix (Fin N) (Fin N) ℝ) (c : Fin N → ℝ)
    (r : ℝ) (K : NNReal)
    (hex : ∀ z, z ∈ ThomsonBoxRoot.closedCube c r → E.Exact N (ext z))
    (hrow : ∀ z, z ∈ ThomsonBoxRoot.closedCube c r → ∀ i : Fin N,
      ∑ j : Fin N, |(if i = j then (1 : ℝ) else 0) - ∑ k : Fin N, Rm i k * E.h (ext z) k j|
        ≤ (K : ℝ)) :
    LipschitzOnWith K (ThomsonBoxRoot.newtonMap (gradMap E) (matCLM Rm))
      (ThomsonBoxRoot.closedCube c r) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_pi_le_iff (mul_nonneg K.coe_nonneg dist_nonneg)]
  intro i
  rw [Real.dist_eq, dist_eq_norm]
  let φ : ℝ → ℝ := fun s =>
    (y i + s * (x - y) i) - ∑ k : Fin N, Rm i k * E.g (ext (y + s • (x - y))) k
  have hφ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt φ
      ((x - y) i - ∑ k : Fin N, Rm i k *
        ∑ j : Fin N, E.h (ext (y + s • (x - y))) k j * (x - y) j) (Set.Icc 0 1) s := by
    intro s hs
    have hz := cube_segment hx hy hs.1 hs.2
    have h1 : HasDerivAt (fun s : ℝ => y i + s * (x - y) i) ((x - y) i) s := by
      simpa using ((hasDerivAt_id' s).mul_const ((x - y) i)).const_add (y i)
    have h2 : HasDerivAt (fun s : ℝ => ∑ k : Fin N, Rm i k * E.g (ext (y + s • (x - y))) k)
        (∑ k : Fin N, Rm i k * ∑ j : Fin N, E.h (ext (y + s • (x - y))) k j * (x - y) j) s := by
      have hk : ∀ k ∈ (Finset.univ : Finset (Fin N)),
          HasDerivAt (fun s : ℝ => Rm i k * E.g (ext (y + s • (x - y))) k)
            (Rm i k * ∑ j : Fin N, E.h (ext (y + s • (x - y))) k j * (x - y) j) s := by
        intro k _
        have hg := shift_deriv (G := fun w => E.g w k) y (x - y) s _
          ((hex _ hz).2.1 (ext (x - y)) k)
        rw [sum_range_ext] at hg
        exact hg.const_mul (Rm i k)
      have hsum := HasDerivAt.sum hk
      convert hsum using 1
      funext s'
      simp
    exact (h1.sub h2).hasDerivWithinAt
  have hb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖(x - y) i - ∑ k : Fin N, Rm i k *
        ∑ j : Fin N, E.h (ext (y + s • (x - y))) k j * (x - y) j‖ ≤ (K : ℝ) * ‖x - y‖ := by
    intro s hs
    rw [Real.norm_eq_abs]
    exact newton_row_bound Rm _ (x - y) i K (hrow _ (cube_segment hx hy hs.1 hs.2) i)
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ hb (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have e1 : φ 1 = ThomsonBoxRoot.newtonMap (gradMap E) (matCLM Rm) x i := by
    simp only [φ, ThomsonBoxRoot.newtonMap, Pi.sub_apply, matCLM_apply, gradMap]
    have : y + (1 : ℝ) • (x - y) = x := by
      funext k
      simp
    rw [this]
    ring
  have e0 : φ 0 = ThomsonBoxRoot.newtonMap (gradMap E) (matCLM Rm) y i := by
    simp only [φ, ThomsonBoxRoot.newtonMap, Pi.sub_apply, matCLM_apply, gradMap]
    have : y + (0 : ℝ) • (x - y) = y := by
      funext k
      simp
    rw [this]
    ring
  rw [e1, e0, Real.norm_eq_abs] at hmv
  simpa using hmv

/-- Row sums of `1 - A` below one make `A` injective. -/
theorem injective_of_rowsum {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (K : ℝ) (hK : K < 1)
    (h : ∀ i : Fin N, ∑ j : Fin N, |(if i = j then (1 : ℝ) else 0) - A i j| ≤ K) :
    Function.Injective A.mulVec := by
  have hlin : ∀ v : Fin N → ℝ, A.mulVec v = 0 → v = 0 := by
    intro v hv
    rcases isEmpty_or_nonempty (Fin N) with hE | hE
    · exact Subsingleton.elim _ _
    have hK0 : 0 ≤ K :=
      le_trans (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (h (Classical.arbitrary _))
    have hle : ‖v‖ ≤ K * ‖v‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hK0 (norm_nonneg v))).mpr (fun i => ?_)
      have hi : (A.mulVec v) i = 0 := by rw [hv]; rfl
      have e : v i = ∑ j : Fin N, ((if i = j then (1 : ℝ) else 0) - A i j) * v j := by
        have h1 : ∑ j : Fin N, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
        have h2 : ∑ j : Fin N, A i j * v j = 0 := by
          simpa [Matrix.mulVec, dotProduct] using hi
        calc v i = v i - 0 := by ring
          _ = ∑ j : Fin N, (if i = j then (1 : ℝ) else 0) * v j - ∑ j : Fin N, A i j * v j := by
              rw [h1, h2]
          _ = _ := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [Real.norm_eq_abs, e]
      calc |∑ j : Fin N, ((if i = j then (1 : ℝ) else 0) - A i j) * v j|
          ≤ ∑ j : Fin N, |((if i = j then (1 : ℝ) else 0) - A i j) * v j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin N, |(if i = j then (1 : ℝ) else 0) - A i j| * ‖v‖ := by
            refine Finset.sum_le_sum (fun j _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
        _ = (∑ j : Fin N, |(if i = j then (1 : ℝ) else 0) - A i j|) * ‖v‖ := by
            rw [Finset.sum_mul]
        _ ≤ K * ‖v‖ := mul_le_mul_of_nonneg_right (h i) (norm_nonneg v)
    have h0 : ‖v‖ ≤ 0 := by nlinarith [norm_nonneg v]
    exact norm_le_zero_iff.mp h0
  intro v w hvw
  have : A.mulVec (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
  exact sub_eq_zero.mp (hlin _ this)

end

end IJet

#print axioms IJet.newton_lipschitz
#print axioms IJet.injective_of_rowsum
