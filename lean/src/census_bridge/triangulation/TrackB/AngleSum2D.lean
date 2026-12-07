import census_bridge.triangulation.TrackB.FacetFan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# Track B, Step 5a: Pure 2D Angle-Sum Identities via `Complex.arg`

Self-contained 2D Euclidean angle-sum lemmas used for the Schlegel-projection proof of
Euler's formula in `SphericalEuler.lean`:
1. `posAngle u v := Complex.arg (toC v / toC u)`: oriented angle in `(0, π)` whenever `0 < det2 (0, 0) u v`.
2. `triangle_angle_sum_pi`: for any positively oriented 2D triangle `(a, b, c)`, the 3 interior angles sum to `π`.
3. `cycle_angle_sum_two_pi`: for a simple cyclic star of `d ≥ 3` nonzero rays `w : Fin d → ℝ × ℝ`
   with `0 < det2 (0, 0) (w i) (w ((i+1)%d))` and no ray `w k` (`k ∉ {i, i+1}`) in the closed `< π`
   sector `[w i, w ((i+1)%d)]`, the angles sum to `2π`.
4. `sector_path_angle_sum`: for a path `w : Fin (m + 1) → ℝ × ℝ` (`1 ≤ m`) with all steps
   `0 < det2 (0, 0) (w r) (w (r+1))` and all intermediate rays `w r` (`0 < r < m`) strictly inside the
   open `< π` sector `(w 0, w m)`, the angles sum to `posAngle (w 0) (w m)`.
-/

namespace Thomson.DelaunayHandoff.SphereTriang.TrackB

open Finset

/-- Embed `ℝ × ℝ` into `ℂ`. -/
def toC (u : ℝ × ℝ) : ℂ := ⟨u.1, u.2⟩

/-- Difference of two 2D points. -/
def sub2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 - b.1, a.2 - b.2)

/-- Oriented angle from `u` to `v` via `Complex.arg (toC v / toC u)`. -/
noncomputable def posAngle (u v : ℝ × ℝ) : ℝ :=
  Complex.arg (toC v / toC u)

lemma toC_ne_zero_of_det2_pos {u v : ℝ × ℝ} (h : 0 < det2 (0, 0) u v) :
    toC u ≠ 0 ∧ toC v ≠ 0 := by
  simp only [det2] at h
  constructor
  · intro hz
    have h1 : u.1 = 0 := congrArg Complex.re hz
    have h2 : u.2 = 0 := congrArg Complex.im hz
    rw [h1, h2] at h; norm_num at h
  · intro hz
    have h1 : v.1 = 0 := congrArg Complex.re hz
    have h2 : v.2 = 0 := congrArg Complex.im hz
    rw [h1, h2] at h; norm_num at h

lemma div_toC_im {u v : ℝ × ℝ} :
    (toC v / toC u).im = det2 (0, 0) u v / (u.1 ^ 2 + u.2 ^ 2) := by
  simp only [toC, det2, Complex.div_im, Complex.normSq_mk]
  ring

lemma posAngle_pos_and_lt_pi {u v : ℝ × ℝ} (h : 0 < det2 (0, 0) u v) :
    0 < posAngle u v ∧ posAngle u v < Real.pi := by
  have ⟨hu, _⟩ := toC_ne_zero_of_det2_pos h
  have hnorm : 0 < u.1 ^ 2 + u.2 ^ 2 := by
    have hne : u.1 ≠ 0 ∨ u.2 ≠ 0 := by
      by_contra hc; push Not at hc; apply hu; exact Complex.ext hc.1 hc.2
    rcases hne with h1 | h2
    · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg u.2]
    · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg u.1]
  have him : 0 < (toC v / toC u).im := by
    rw [div_toC_im]; exact div_pos h hnorm
  have hsin_pos : 0 < Real.sin (Complex.arg (toC v / toC u)) := by
    rw [Complex.sin_arg]
    exact div_pos him (norm_pos_iff.mpr (div_ne_zero (toC_ne_zero_of_det2_pos h).2 hu))
  have harg_pos : 0 < Complex.arg (toC v / toC u) := by
    by_contra hle; push Not at hle
    have hlo := Complex.neg_pi_lt_arg (toC v / toC u)
    have hnn : 0 ≤ Real.sin (-Complex.arg (toC v / toC u)) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [Real.sin_neg] at hnn
    linarith
  exact ⟨harg_pos,
    lt_of_le_of_ne (Complex.arg_le_pi _) (fun heq => by
      have him0 : (toC v / toC u).im = 0 := (Complex.arg_eq_pi_iff.mp heq).2
      linarith)⟩

/-- `Complex.exp (posAngle u v * I) = (toC v / toC u) / ‖toC v / toC u‖`. -/
lemma exp_posAngle_mul_I {u v : ℝ × ℝ} (hu : toC u ≠ 0) (hv : toC v ≠ 0) :
    Complex.exp (posAngle u v * Complex.I) = (toC v / toC u) / (‖toC v / toC u‖ : ℂ) := by
  have hz : toC v / toC u ≠ 0 := div_ne_zero hv hu
  have hnorm : (‖toC v / toC u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h := Complex.norm_mul_exp_arg_mul_I (toC v / toC u)
  rw [eq_div_iff hnorm, mul_comm]
  exact h

/-- If `z ≠ 0` has `Complex.exp (θ * I) = z / ‖z‖` and `0 < θ < π`, then `0 < z.im` and `Complex.arg z = θ`. -/
lemma arg_eq_of_exp_eq {z : ℂ} (hz : z ≠ 0) {θ : ℝ} (hlo : -Real.pi < θ) (hhi : θ ≤ Real.pi)
    (hexp : Complex.exp (θ * Complex.I) = z / (‖z‖ : ℂ)) :
    Complex.arg z = θ := by
  have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have h1 : Complex.exp (Complex.arg z * Complex.I) = Complex.exp (θ * Complex.I) := by
    rw [hexp, eq_div_iff hnorm, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I z
  rw [Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨k, hk⟩ := h1
  have hk_real : Complex.arg z = θ + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp at him
    linarith
  have hlo_a := Complex.neg_pi_lt_arg z
  have hhi_a := Complex.arg_le_pi z
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hlt1' : k < 1 := by exact_mod_cast hlt1
    have hgt1' : -1 < k := by exact_mod_cast hgt1
    omega
  rw [hk0] at hk_real
  simp at hk_real
  exact hk_real

/-- Any positively oriented 2D triangle `(a, b, c)` has interior angles summing to `π`. -/
theorem triangle_angle_sum_pi {a b c : ℝ × ℝ} (h : 0 < det2 a b c) :
    posAngle (sub2 b a) (sub2 c a) +
    posAngle (sub2 c b) (sub2 a b) +
    posAngle (sub2 a c) (sub2 b c) = Real.pi := by
  have h1 : 0 < det2 (0, 0) (sub2 b a) (sub2 c a) := by simp only [det2, sub2] at h ⊢; linarith
  have h2 : 0 < det2 (0, 0) (sub2 c b) (sub2 a b) := by simp only [det2, sub2] at h ⊢; linarith
  have h3 : 0 < det2 (0, 0) (sub2 a c) (sub2 b c) := by simp only [det2, sub2] at h ⊢; linarith
  obtain ⟨hα0, hαπ⟩ := posAngle_pos_and_lt_pi h1
  obtain ⟨hβ0, hβπ⟩ := posAngle_pos_and_lt_pi h2
  obtain ⟨hγ0, hγπ⟩ := posAngle_pos_and_lt_pi h3
  obtain ⟨hba, hca⟩ := toC_ne_zero_of_det2_pos h1
  obtain ⟨hcb, hab⟩ := toC_ne_zero_of_det2_pos h2
  obtain ⟨hac, hbc⟩ := toC_ne_zero_of_det2_pos h3
  let z1 := toC (sub2 c a) / toC (sub2 b a)
  let z2 := toC (sub2 a b) / toC (sub2 c b)
  let z3 := toC (sub2 b c) / toC (sub2 a c)
  have hprod : z1 * z2 * z3 = -1 := by
    have he1 : toC (sub2 a b) = -toC (sub2 b a) := by apply Complex.ext <;> simp [toC, sub2]
    have he2 : toC (sub2 b c) = -toC (sub2 c b) := by apply Complex.ext <;> simp [toC, sub2]
    have he3 : toC (sub2 c a) = -toC (sub2 a c) := by apply Complex.ext <;> simp [toC, sub2]
    dsimp [z1, z2, z3]
    rw [he1, he2, he3]
    field_simp [hba, hcb, hac]
  have hnorm_prod : ‖z1‖ * ‖z2‖ * ‖z3‖ = 1 := by
    rw [← norm_mul, ← norm_mul, hprod, norm_neg, norm_one]
  have hexp : Complex.exp (((posAngle (sub2 b a) (sub2 c a) +
      posAngle (sub2 c b) (sub2 a b) + posAngle (sub2 a c) (sub2 b c) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.exp_pi_mul_I]
    push_cast
    rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add,
      exp_posAngle_mul_I hba hca, exp_posAngle_mul_I hcb hab, exp_posAngle_mul_I hac hbc]
    change (z1 / (‖z1‖ : ℂ)) * (z2 / (‖z2‖ : ℂ)) * (z3 / (‖z3‖ : ℂ)) = -1
    have hn1 : (‖z1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hca hba))
    have hn2 : (‖z2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hab hcb))
    have hn3 : (‖z3‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (div_ne_zero hbc hac))
    rw [div_mul_div_comm, div_mul_div_comm, hprod]
    have hden : (‖z1‖ : ℂ) * (‖z2‖ : ℂ) * (‖z3‖ : ℂ) = 1 := by
      exact_mod_cast hnorm_prod
    rw [hden, div_one]
  rw [Complex.exp_eq_exp_iff_exists_int] at hexp
  obtain ⟨k, hk⟩ := hexp
  have hreal : posAngle (sub2 b a) (sub2 c a) + posAngle (sub2 c b) (sub2 a b) +
      posAngle (sub2 a c) (sub2 b c) = Real.pi + k * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp at him
    linarith
  have hk0 : k = 0 := by
    have hlt1 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have hgt1 : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hlt1' : k < 1 := by exact_mod_cast hlt1
    have hgt1' : -1 < k := by exact_mod_cast hgt1
    omega
  rw [hk0] at hreal
  simp at hreal
  exact hreal

/-- Winding-number-1 angle sum: if `w : Fin d → ℝ × ℝ` (`3 ≤ d`) has positive steps
`0 < det2 (0, 0) (w i) (w ((i+1)%d))` and no ray `w 0` lies in the closed `< π` sector
`{s • w r + t • w (r+1) | 0 ≤ s, 0 ≤ t, 0 < s + t}` for any `1 ≤ r`, `r + 1 < d`,
then `∑ i : Fin d, posAngle (w i) (w ((i+1)%d)) = 2π`. -/
theorem cycle_angle_sum_two_pi {d : ℕ} (hd : 3 ≤ d)
    (w : Fin d → ℝ × ℝ)
    (hstep : ∀ i : Fin d, 0 < det2 (0, 0) (w i) (w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩))
    (hnosector : ∀ (r : ℕ) (_hr1 : 1 ≤ r) (hr2 : r + 1 < d),
      ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → 0 < s + t →
        (w ⟨0, by omega⟩).1 = s * (w ⟨r, by omega⟩).1 + t * (w ⟨r + 1, hr2⟩).1 →
        (w ⟨0, by omega⟩).2 = s * (w ⟨r, by omega⟩).2 + t * (w ⟨r + 1, hr2⟩).2 → False) :
    ∑ i : Fin d, posAngle (w i) (w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = 2 * Real.pi := by
  have hne : ∀ i : Fin d, toC (w i) ≠ 0 := fun i => (toC_ne_zero_of_det2_pos (hstep i)).1
  have hpos_step : ∀ i : Fin d,
      0 < posAngle (w i) (w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) ∧
      posAngle (w i) (w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) < Real.pi :=
    fun i => posAngle_pos_and_lt_pi (hstep i)
  -- Partial sums `A k = ∑_{j < k} posAngle (w j) (w ((j+1)%d))` for `k ≤ d`.
  let step : ℕ → ℝ := fun j =>
    if hj : j < d then posAngle (w ⟨j, hj⟩) (w ⟨(j + 1) % d, Nat.mod_lt _ (by omega)⟩) else 0
  let A : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, step j
  have hAd : A d = ∑ i : Fin d, posAngle (w i) (w ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    dsimp [A, step]
    rw [← Fin.sum_univ_eq_sum_range (fun j =>
      if hj : j < d then posAngle (w ⟨j, hj⟩) (w ⟨(j + 1) % d, Nat.mod_lt _ (by omega)⟩) else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  -- Inductive relation: `exp (A k * I) = (toC (w (k % d)) / toC (w 0)) / ‖...‖`!
  have hexp_A : ∀ k : ℕ, k ≤ d →
      Complex.exp ((A k : ℂ) * Complex.I) =
      (toC (w ⟨k % d, Nat.mod_lt _ (by omega)⟩) / toC (w ⟨0, by omega⟩)) /
      (‖toC (w ⟨k % d, Nat.mod_lt _ (by omega)⟩) / toC (w ⟨0, by omega⟩)‖ : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [A, Finset.range_zero, Finset.sum_empty, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, Nat.zero_mod, div_self (hne ⟨0, by omega⟩), norm_one,
        Complex.ofReal_one, div_one]
    | succ k ih =>
      intro hk
      have hkd : k < d := by omega
      have hmodk : k % d = k := Nat.mod_eq_of_lt hkd
      have hA_succ : A (k + 1) = A k + posAngle (w ⟨k, hkd⟩) (w ⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
        simp only [A, Finset.sum_range_succ, step, dif_pos hkd]
      rw [hA_succ, Complex.ofReal_add, add_mul, Complex.exp_add, ih (by omega),
        exp_posAngle_mul_I (hne ⟨k, hkd⟩) (hne ⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩)]
      have hwk_eq : (⟨k % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k, hkd⟩ := Fin.ext hmodk
      rw [hwk_eq]
      set z0 := toC (w ⟨0, by omega⟩)
      set zk := toC (w ⟨k, hkd⟩)
      set zk1 := toC (w ⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩)
      have hz0 : z0 ≠ 0 := hne _
      have hzk : zk ≠ 0 := hne _
      have hzk1 : zk1 ≠ 0 := hne _
      rw [div_mul_div_comm]
      have hnum : (zk / z0) * (zk1 / zk) = zk1 / z0 := by field_simp [hz0, hzk]
      have hden : (‖zk / z0‖ : ℂ) * (‖zk1 / zk‖ : ℂ) = (‖zk1 / z0‖ : ℂ) := by
        rw [← Complex.ofReal_mul, ← norm_mul, hnum]
      rw [hnum, hden]
  -- At `k = d`, `exp (A d * I) = 1`, so `A d = 2 m π` for some `m : ℤ`!
  have hAd_exp : Complex.exp ((A d : ℂ) * Complex.I) = Complex.exp (0 : ℂ) := by
    have h := hexp_A d le_rfl
    simp only [Nat.mod_self, div_self (hne ⟨0, by omega⟩), norm_one, Complex.ofReal_one,
      div_one] at h
    simpa using h
  rw [Complex.exp_eq_exp_iff_exists_int] at hAd_exp
  obtain ⟨m, hm⟩ := hAd_exp
  have hAd_eq : A d = m * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    simp at him
    linarith
  have hAd_pos : 0 < A d := by
    rw [hAd]
    exact Finset.sum_pos (fun i _ => (hpos_step i).1) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hm_ge1 : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := by nlinarith [Real.pi_pos]
    have : 0 < m := by exact_mod_cast this
    omega
  -- Prove `m = 1` by contradiction if `2 ≤ m`!
  have hm_eq1 : m = 1 := by
    by_contra hne1
    have hm_ge2 : 2 ≤ m := by omega
    have hAd_ge4 : 4 * Real.pi ≤ A d := by
      have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
      nlinarith [Real.pi_pos]
    -- Find the first `r < d` with `A r < 2π ≤ A (r + 1)`!
    have hex_r : ∃ r : ℕ, r < d ∧ A r < 2 * Real.pi ∧ 2 * Real.pi ≤ A (r + 1) := by
      have hfind : ∀ k : ℕ, k ≤ d → 2 * Real.pi ≤ A k →
          ∃ r : ℕ, r < k ∧ A r < 2 * Real.pi ∧ 2 * Real.pi ≤ A (r + 1) := by
        intro k
        induction k with
        | zero =>
          intro _ h0; simp [A] at h0; linarith [Real.pi_pos]
        | succ k' ih =>
          intro hk hsucc
          by_cases hlt : A k' < 2 * Real.pi
          · exact ⟨k', by omega, hlt, hsucc⟩
          · obtain ⟨r, hrk, h1, h2⟩ := ih (by omega) (le_of_not_gt hlt)
            exact ⟨r, by omega, h1, h2⟩
      exact hfind d le_rfl (by linarith [Real.pi_pos])
    obtain ⟨r, hrd, hAr_lt, hAr1_ge⟩ := hex_r
    -- Notice `1 ≤ r` (since `A 1 < π < 2π`) and `r + 1 < d` (since `A (r + 1) < 3π < 4π ≤ A d`)!
    have hr1 : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      subst hr0
      have hA1 : A 1 = posAngle (w ⟨0, by omega⟩) (w ⟨1 % d, Nat.mod_lt _ (by omega)⟩) := by
        simp [A, step, (by omega : 0 < d)]
      have hltπ := (hpos_step ⟨0, by omega⟩).2
      linarith [Real.pi_pos]
    have hr2 : r + 1 < d := by
      have hstep_r : A (r + 1) - A r = posAngle (w ⟨r, hrd⟩) (w ⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
        simp [A, Finset.sum_range_succ, step, dif_pos hrd]
      have hltπ := (hpos_step ⟨r, hrd⟩).2
      have hAr1_lt3 : A (r + 1) < 3 * Real.pi := by linarith
      by_contra hge
      have heqd : r + 1 = d := by omega
      rw [heqd] at hAr1_lt3
      linarith [Real.pi_pos]
    -- Now `w 0` lies in the closed `< π` sector `[w r, w (r + 1)]`!
    -- Compute `det2 (0, 0) (w r) (w 0) ≥ 0` and `det2 (0, 0) (w 0) (w (r + 1)) ≥ 0` from `hexp_A`!
    have hstep_r : A (r + 1) - A r = posAngle (w ⟨r, hrd⟩) (w ⟨r + 1, hr2⟩) := by
      simp only [A, Finset.sum_range_succ, step, dif_pos hrd]
      have hmod : (r + 1) % d = r + 1 := Nat.mod_eq_of_lt hr2
      have hfin : (⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r + 1, hr2⟩ := Fin.ext hmod
      rw [hfin]; ring
    have hltπ := (hpos_step ⟨r, hrd⟩).2
    have hAr1_lt3 : A (r + 1) < 3 * Real.pi := by
      have hmod : (r + 1) % d = r + 1 := Nat.mod_eq_of_lt hr2
      have hfin : (⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r + 1, hr2⟩ := Fin.ext hmod
      rw [hfin] at hltπ; linarith
    have hAr_gtπ : Real.pi < A r := by
      have hmod : (r + 1) % d = r + 1 := Nat.mod_eq_of_lt hr2
      have hfin : (⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r + 1, hr2⟩ := Fin.ext hmod
      rw [hfin] at hltπ; linarith
    -- From `hexp_A r`: `toC (w r) / toC (w 0)` has `im = ‖...‖ * sin(A r) < 0` (since `π < A r < 2π`)!
    -- Hence `0 < det2 (0, 0) (w r) (w 0)`!
    have hdet1 : 0 < det2 (0, 0) (w ⟨r, hrd⟩) (w ⟨0, by omega⟩) := by
      have h := hexp_A r (by omega)
      have hmod : r % d = r := Nat.mod_eq_of_lt hrd
      have hfin : (⟨r % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r, hrd⟩ := Fin.ext hmod
      rw [hfin] at h
      have him := congrArg Complex.im h
      rw [Complex.exp_ofReal_mul_I_im] at him
      have hsin_neg : Real.sin (A r) < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (x := A r - Real.pi) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this; linarith
      have hnorm_pos : 0 < ‖toC (w ⟨r, hrd⟩) / toC (w ⟨0, by omega⟩)‖ :=
        norm_pos_iff.mpr (div_ne_zero (hne _) (hne _))
      have him_div : (toC (w ⟨r, hrd⟩) / toC (w ⟨0, by omega⟩)).im < 0 := by
        have h1 : (toC (w ⟨r, hrd⟩) / toC (w ⟨0, by omega⟩) /
            (‖toC (w ⟨r, hrd⟩) / toC (w ⟨0, by omega⟩)‖ : ℂ)).im =
            (toC (w ⟨r, hrd⟩) / toC (w ⟨0, by omega⟩)).im /
            ‖toC (w ⟨r, hrd⟩) / toC (w ⟨0, by omega⟩)‖ := by
          rw [Complex.div_ofReal_im]
        rw [h1] at him
        nlinarith [div_mul_cancel₀ (toC (w ⟨r, hrd⟩) / toC (w ⟨0, by omega⟩)).im hnorm_pos.ne']
      rw [div_toC_im] at him_div
      have hsq_pos : 0 < (w ⟨0, by omega⟩).1 ^ 2 + (w ⟨0, by omega⟩).2 ^ 2 := by
        have hne0 := hne ⟨0, by omega⟩
        have : (w ⟨0, by omega⟩).1 ≠ 0 ∨ (w ⟨0, by omega⟩).2 ≠ 0 := by
          by_contra hc; push Not at hc; exact hne0 (Complex.ext hc.1 hc.2)
        rcases this with h1 | h2
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (w ⟨0, by omega⟩).2]
        · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (w ⟨0, by omega⟩).1]
      have hneg : det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨r, hrd⟩) < 0 := by
        nlinarith [div_mul_cancel₀ (det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨r, hrd⟩)) hsq_pos.ne']
      rw [det2_swap] at hneg; linarith
    -- From `hexp_A (r + 1)`: `2π ≤ A (r + 1) < 3π`, so `sin(A (r + 1)) ≥ 0`, hence `0 ≤ det2 (0, 0) (w 0) (w (r + 1))`!
    have hdet2 : 0 ≤ det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨r + 1, hr2⟩) := by
      have h := hexp_A (r + 1) (by omega)
      have hmod : (r + 1) % d = r + 1 := Nat.mod_eq_of_lt hr2
      have hfin : (⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r + 1, hr2⟩ := Fin.ext hmod
      rw [hfin] at h
      have him := congrArg Complex.im h
      rw [Complex.exp_ofReal_mul_I_im] at him
      have hsin_nn : 0 ≤ Real.sin (A (r + 1)) := by
        have h1 : Real.sin (A (r + 1)) = Real.sin (A (r + 1) - 2 * Real.pi) := by
          rw [Real.sin_sub_two_pi]
        rw [h1]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hnorm_pos : 0 < ‖toC (w ⟨r + 1, hr2⟩) / toC (w ⟨0, by omega⟩)‖ :=
        norm_pos_iff.mpr (div_ne_zero (hne _) (hne _))
      have him_div : 0 ≤ (toC (w ⟨r + 1, hr2⟩) / toC (w ⟨0, by omega⟩)).im := by
        have h1 : (toC (w ⟨r + 1, hr2⟩) / toC (w ⟨0, by omega⟩) /
            (‖toC (w ⟨r + 1, hr2⟩) / toC (w ⟨0, by omega⟩)‖ : ℂ)).im =
            (toC (w ⟨r + 1, hr2⟩) / toC (w ⟨0, by omega⟩)).im /
            ‖toC (w ⟨r + 1, hr2⟩) / toC (w ⟨0, by omega⟩)‖ := by
          rw [Complex.div_ofReal_im]
        rw [h1] at him
        nlinarith [div_mul_cancel₀ (toC (w ⟨r + 1, hr2⟩) / toC (w ⟨0, by omega⟩)).im hnorm_pos.ne']
      rw [div_toC_im] at him_div
      have hsq_pos : 0 < (w ⟨0, by omega⟩).1 ^ 2 + (w ⟨0, by omega⟩).2 ^ 2 := by
        have hne0 := hne ⟨0, by omega⟩
        have : (w ⟨0, by omega⟩).1 ≠ 0 ∨ (w ⟨0, by omega⟩).2 ≠ 0 := by
          by_contra hc; push Not at hc; exact hne0 (Complex.ext hc.1 hc.2)
        rcases this with h1 | h2
        · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (w ⟨0, by omega⟩).2]
        · nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (w ⟨0, by omega⟩).1]
      nlinarith [div_mul_cancel₀ (det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨r + 1, hr2⟩)) hsq_pos.ne']
    -- Solve `w 0 = s • w r + t • w (r + 1)` via Cramer's rule!
    have hD : 0 < det2 (0, 0) (w ⟨r, hrd⟩) (w ⟨r + 1, hr2⟩) := by
      have h := hstep ⟨r, hrd⟩
      have hmod : (r + 1) % d = r + 1 := Nat.mod_eq_of_lt hr2
      have hfin : (⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨r + 1, hr2⟩ := Fin.ext hmod
      rwa [hfin] at h
    set D := det2 (0, 0) (w ⟨r, hrd⟩) (w ⟨r + 1, hr2⟩)
    let s := det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨r + 1, hr2⟩) / D
    let t := det2 (0, 0) (w ⟨r, hrd⟩) (w ⟨0, by omega⟩) / D
    have hs_nn : 0 ≤ s := div_nonneg hdet2 hD.le
    have ht_pos : 0 < t := div_pos hdet1 hD
    have hD_ne : D ≠ 0 := hD.ne'
    have hx : (w ⟨0, by omega⟩).1 = s * (w ⟨r, hrd⟩).1 + t * (w ⟨r + 1, hr2⟩).1 := by
      dsimp [s, t]; field_simp [hD_ne]; simp only [D, det2]; ring
    have hy : (w ⟨0, by omega⟩).2 = s * (w ⟨r, hrd⟩).2 + t * (w ⟨r + 1, hr2⟩).2 := by
      dsimp [s, t]; field_simp [hD_ne]; simp only [D, det2]; ring
    exact hnosector r hr1 hr2 s t hs_nn ht_pos.le (by linarith) hx hy
  rw [← hAd, hAd_eq, hm_eq1]
  simp

/-- Path angle sum inside a `< π` sector: if `w : Fin (m + 1) → ℝ × ℝ` (`1 ≤ m`) has
`0 < det2 (0, 0) (w 0) (w m)`, every step `0 < det2 (0, 0) (w r) (w (r+1))`, and every
intermediate ray `w r` (`0 < r < m`) satisfies `0 < det2 (0, 0) (w 0) (w r)` and
`0 < det2 (0, 0) (w r) (w m)`, then
`∑ r : Fin m, posAngle (w r) (w (r + 1)) = posAngle (w 0) (w m)`. -/
theorem sector_path_angle_sum {m : ℕ} (hm : 1 ≤ m)
    (w : Fin (m + 1) → ℝ × ℝ)
    (hspan : 0 < det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨m, by omega⟩))
    (hstep : ∀ r : Fin m, 0 < det2 (0, 0) (w ⟨r.val, by omega⟩) (w ⟨r.val + 1, by omega⟩))
    (hmid : ∀ (r : ℕ) (hr0 : 0 < r) (hrm : r < m),
      0 < det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨r, by omega⟩)) :
    ∑ r : Fin m, posAngle (w ⟨r.val, by omega⟩) (w ⟨r.val + 1, by omega⟩) =
      posAngle (w ⟨0, by omega⟩) (w ⟨m, by omega⟩) := by
  have hne : ∀ idx : Fin (m + 1), toC (w idx) ≠ 0 := by
    intro idx
    by_cases h0 : idx.val < m
    · exact (toC_ne_zero_of_det2_pos (hstep ⟨idx.val, h0⟩)).1
    · have : idx = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [this]; exact (toC_ne_zero_of_det2_pos hspan).2
  -- Prove by induction on `k` (`1 ≤ k ≤ m`) that `∑_{r < k} posAngle (w r) (w (r+1)) = posAngle (w 0) (w k)`!
  have hind : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m),
      (∑ r ∈ Finset.range k,
        if hr : r < m then posAngle (w ⟨r, by omega⟩) (w ⟨r + 1, by omega⟩) else 0) =
      posAngle (w ⟨0, by omega⟩) (w ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k' ih =>
      intro _ hk'm
      by_cases hk0 : k' = 0
      · subst hk0
        simp [show 0 < m by omega]
      · have hk1 : 1 ≤ k' := by omega
        rw [Finset.sum_range_succ, ih hk1 (by omega), dif_pos (by omega : k' < m)]
        have hdet_0k : 0 < det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨k', by omega⟩) :=
          hmid k' (by omega) (by omega)
        have hdet_kk1 : 0 < det2 (0, 0) (w ⟨k', by omega⟩) (w ⟨k' + 1, by omega⟩) :=
          hstep ⟨k', by omega⟩
        have hdet_0k1 : 0 < det2 (0, 0) (w ⟨0, by omega⟩) (w ⟨k' + 1, by omega⟩) := by
          by_cases heqm : k' + 1 = m
          · have : (⟨k' + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := Fin.ext heqm
            rw [this]; exact hspan
          · exact hmid (k' + 1) (by omega) (by omega)
        obtain ⟨h1_pos, h1_lt⟩ := posAngle_pos_and_lt_pi hdet_0k
        obtain ⟨h2_pos, h2_lt⟩ := posAngle_pos_and_lt_pi hdet_kk1
        obtain ⟨h3_pos, h3_lt⟩ := posAngle_pos_and_lt_pi hdet_0k1
        -- `exp((θ₁ + θ₂) * I) = exp(θ₃ * I)` with `θ₁ + θ₂ ∈ (0, 2π)` and `θ₃ ∈ (0, π)`!
        have hexp : Complex.exp (((posAngle (w ⟨0, by omega⟩) (w ⟨k', by omega⟩) +
            posAngle (w ⟨k', by omega⟩) (w ⟨k' + 1, by omega⟩) : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((posAngle (w ⟨0, by omega⟩) (w ⟨k' + 1, by omega⟩) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_add, add_mul, Complex.exp_add,
            exp_posAngle_mul_I (hne ⟨0, by omega⟩) (hne ⟨k', by omega⟩),
            exp_posAngle_mul_I (hne ⟨k', by omega⟩) (hne ⟨k' + 1, by omega⟩),
            exp_posAngle_mul_I (hne ⟨0, by omega⟩) (hne ⟨k' + 1, by omega⟩)]
          set z0 := toC (w ⟨0, by omega⟩)
          set zk := toC (w ⟨k', by omega⟩)
          set zk1 := toC (w ⟨k' + 1, by omega⟩)
          have hz0 : z0 ≠ 0 := hne _
          have hzk : zk ≠ 0 := hne _
          rw [div_mul_div_comm]
          have hnum : (zk / z0) * (zk1 / zk) = zk1 / z0 := by field_simp [hz0, hzk]
          have hden : (‖zk / z0‖ : ℂ) * (‖zk1 / zk‖ : ℂ) = (‖zk1 / z0‖ : ℂ) := by
            rw [← Complex.ofReal_mul, ← norm_mul, hnum]
          rw [hnum, hden]
        rw [Complex.exp_eq_exp_iff_exists_int] at hexp
        obtain ⟨j, hj⟩ := hexp
        have hreal : posAngle (w ⟨0, by omega⟩) (w ⟨k', by omega⟩) +
            posAngle (w ⟨k', by omega⟩) (w ⟨k' + 1, by omega⟩) =
            posAngle (w ⟨0, by omega⟩) (w ⟨k' + 1, by omega⟩) + j * (2 * Real.pi) := by
          have him := congrArg Complex.im hj
          simp at him
          exact him
        have hj0 : j = 0 := by
          have hlt1 : (j : ℝ) < 1 := by nlinarith [Real.pi_pos]
          have hgt1 : (-1 : ℝ) < (j : ℝ) := by nlinarith [Real.pi_pos]
          have hlt1' : j < 1 := by exact_mod_cast hlt1
          have hgt1' : -1 < j := by exact_mod_cast hgt1
          omega
        rw [hj0] at hreal
        simp at hreal
        exact hreal
  have h := hind m hm le_rfl
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun r =>
    if hr : r < m then posAngle (w ⟨r, by omega⟩) (w ⟨r + 1, by omega⟩) else 0)]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [r.isLt]

end Thomson.DelaunayHandoff.SphereTriang.TrackB

#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.triangle_angle_sum_pi
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.cycle_angle_sum_two_pi
#print axioms Thomson.DelaunayHandoff.SphereTriang.TrackB.sector_path_angle_sum
