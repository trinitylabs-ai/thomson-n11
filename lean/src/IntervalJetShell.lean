import Mathlib
import IntervalJetShellCore
import IntervalJetConvex

/-!
# Interval jets: energy growth from a weighted bound on the Hessian variation

Tools for the outer cube (Codex leaf 450: weighted row sums of the
third-derivative variation of `Uᵀ Hess U`), integrated from an exact critical
point instead of the rational center.

* `weighted_sound`       : meaning of `checkWeighted`;
* `le_mul_symVar`        : a bound by both `varSum i j` and `varSum j i` is a bound by `symVar`;
* `weighted_gershgorin`  : `|Σ D_ij w_i w_j| ≤ L Σ w_i²` side needed, for symmetric `D` with
                           `|D_ij| ≤ C_ij` and `Σ_j C_ij a_j ≤ L a_i`, weights `a_i > 0`;
* `scalar_cubic_lower`   : `f'(0) = 0`, `f'' ≥ A - B s` on `[0,1]` gives `f 1 ≥ f 0 + A/2 - B/6`;
* `growth_of_hessian_affine` : the same along a segment from a critical point;
* `cube_segment_radius`  : a point of the segment at parameter `s` lies in the cube of the
                           interpolated radius.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace IJet

noncomputable section
open Finset

/-! ### The weighted row-sum check -/

theorem imin_cases (a b : Int) : imin a b = a ∨ imin a b = b := by
  unfold imin
  by_cases h : a ≤ b
  · left
    simp [h]
  · right
    simp [h]

theorem le_mul_symVar {N : ℕ} {Ws : List (List (List Int))} {i j : ℕ} {x r : ℝ}
    (h1 : x ≤ r * ((varSum N Ws i j : ℝ) / (S : ℝ)))
    (h2 : x ≤ r * ((varSum N Ws j i : ℝ) / (S : ℝ))) :
    x ≤ r * ((symVar N Ws i j : ℝ) / (S : ℝ)) := by
  unfold symVar
  rcases imin_cases (varSum N Ws i j) (varSum N Ws j i) with h | h
  · rw [h]
    exact h1
  · rw [h]
    exact h2

theorem weighted_sound {N : ℕ} {Ws : List (List (List Int))} {a : List Int} {L : Int}
    (hc : checkWeighted N Ws a L = true) (i : ℕ) (hi : i < N) :
    (0 : ℝ) < ((nth 0 a i : ℤ) : ℝ) ∧
      ∑ j ∈ range N, ((symVar N Ws i j : ℝ) / (S : ℝ)) * ((nth 0 a j : ℤ) : ℝ)
        ≤ ((L : ℝ) / (S : ℝ)) * ((nth 0 a i : ℤ) : ℝ) := by
  have hS := S_real_pos
  have h1 := allRange_spec N hc i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hpos, hrow⟩ := h1
  constructor
  · exact_mod_cast hpos
  · have h2 := (Int.cast_le (R := ℝ)).mpr hrow
    rw [sumRangeInt_cast] at h2
    push_cast at h2
    have e : ∑ j ∈ range N, ((symVar N Ws i j : ℝ) / (S : ℝ)) * ((nth 0 a j : ℤ) : ℝ)
        = (∑ j ∈ range N, (symVar N Ws i j : ℝ) * ((nth 0 a j : ℤ) : ℝ)) / (S : ℝ) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [e, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 hS.le

/-! ### Weighted diagonal dominance -/

/-- The matrix that reduces the weighted bound to plain diagonal dominance. -/
def wP (D : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (L : ℝ) (i j : ℕ) : ℝ :=
  a i * D i j * a j + if j = i then L * a i * a i else 0

theorem weighted_gershgorin (N : ℕ) (D C : ℕ → ℕ → ℝ) (a : ℕ → ℝ) (L : ℝ)
    (hsym : ∀ i j, D i j = D j i) (ha : ∀ i, i < N → 0 < a i)
    (hD : ∀ i j, i < N → j < N → |D i j| ≤ C i j)
    (hrow : ∀ i, i < N → ∑ j ∈ range N, C i j * a j ≤ L * a i) (w : ℕ → ℝ) :
    -(L * ∑ i ∈ range N, (w i) ^ 2) ≤ ∑ i ∈ range N, ∑ j ∈ range N, D i j * w i * w j := by
  have hPsym : ∀ i j, wP D a L i j = wP D a L j i := by
    intro i j
    unfold wP
    by_cases h : j = i
    · rw [h]
    · have h' : ¬ i = j := fun e => h e.symm
      rw [if_neg h, if_neg h', hsym i j]
      ring
  have hdom : ∀ i, i < N →
      (0 : ℝ) + ∑ j ∈ range N, (if j = i then (0 : ℝ) else |wP D a L i j|)
        ≤ wP D a L i i := by
    intro i hi
    have hai := ha i hi
    have hterm : ∀ j ∈ range N, (if j = i then (0 : ℝ) else |wP D a L i j|)
        ≤ a i * (C i j * a j) - (if j = i then a i * (C i i * a i) else 0) := by
      intro j hj
      have haj := ha j (mem_range.mp hj)
      by_cases h : j = i
      · rw [if_pos h, if_pos h, h]
        exact le_of_eq (sub_self _).symm
      · rw [if_neg h, if_neg h, sub_zero]
        have e : wP D a L i j = a i * D i j * a j := by
          unfold wP
          rw [if_neg h, add_zero]
        rw [e, abs_mul, abs_mul, abs_of_pos hai, abs_of_pos haj]
        have h0 := hD i j hi (mem_range.mp hj)
        have h1 := mul_le_mul_of_nonneg_left h0 hai.le
        have h2 := mul_le_mul_of_nonneg_right h1 haj.le
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' (range N) i,
      if_pos (mem_range.mpr hi)] at hsum
    have hr := mul_le_mul_of_nonneg_left (hrow i hi) hai.le
    have hii := hD i i hi hi
    have hDii : -(C i i) ≤ D i i := by linarith [neg_abs_le (D i i)]
    have hsq := mul_le_mul_of_nonneg_left hDii (mul_nonneg hai.le hai.le)
    have e : wP D a L i i = a i * D i i * a i + L * a i * a i := by
      unfold wP
      rw [if_pos rfl]
    rw [e, zero_add]
    nlinarith [hsum, hr, hsq]
  have hG : (0 : ℝ) * ∑ i ∈ range N, (w i / a i) ^ 2
      ≤ ∑ i ∈ range N, ∑ j ∈ range N, wP D a L i j * (w i / a i) * (w j / a j) :=
    gershgorin N (wP D a L) 0 hPsym hdom (fun i => w i / a i)
  have hrowsum : ∀ i ∈ range N,
      ∑ j ∈ range N, wP D a L i j * (w i / a i) * (w j / a j)
        = (∑ j ∈ range N, D i j * w i * w j) + L * (w i) ^ 2 := by
    intro i hi
    have hai := (ha i (mem_range.mp hi)).ne'
    have hwi : a i * (w i / a i) = w i := by field_simp
    have hj : ∀ j ∈ range N, wP D a L i j * (w i / a i) * (w j / a j)
        = D i j * w i * w j + (if j = i then L * (w i) ^ 2 else 0) := by
      intro j hj
      have haj := (ha j (mem_range.mp hj)).ne'
      have hwj : a j * (w j / a j) = w j := by field_simp
      have e : wP D a L i j * (w i / a i) * (w j / a j)
          = D i j * (a i * (w i / a i)) * (a j * (w j / a j))
            + (if j = i then L * (a i * (w i / a i)) ^ 2 else 0) := by
        unfold wP
        by_cases h : j = i
        · rw [if_pos h, if_pos h, h]
          ring
        · rw [if_neg h, if_neg h]
          ring
      rw [e, hwi, hwj]
    rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, Finset.sum_ite_eq' (range N) i,
      if_pos hi]
  rw [zero_mul, Finset.sum_congr rfl hrowsum, Finset.sum_add_distrib, ← Finset.mul_sum] at hG
  linarith

/-! ### Growth from an affine lower bound on the second derivative -/

theorem scalar_cubic_lower (f g h : ℝ → ℝ) (A B : ℝ)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (g s) s)
    (hg : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (h s) s)
    (hg0 : g 0 = 0)
    (hh : ∀ s ∈ Set.Icc (0 : ℝ) 1, A - B * s ≤ h s) :
    f 0 + (A / 2 - B / 6) ≤ f 1 := by
  let F : ℝ → ℝ := fun s => f s - (A / 2 * (s * s) - B / 6 * (s * s * s))
  let G : ℝ → ℝ := fun s => g s - (A * s - B / 2 * (s * s))
  have hP : ∀ s : ℝ, HasDerivAt (fun x : ℝ => A / 2 * (x * x) - B / 6 * (x * x * x))
      (A * s - B / 2 * (s * s)) s := by
    intro s
    have hid := hasDerivAt_id' s
    have h2 := hid.mul hid
    have h3 := h2.mul hid
    have h4 := (h2.const_mul (A / 2)).sub (h3.const_mul (B / 6))
    exact h4.congr_deriv (by simp only [Pi.mul_apply]; ring)
  have hQ : ∀ s : ℝ, HasDerivAt (fun x : ℝ => A * x - B / 2 * (x * x)) (A - B * s) s := by
    intro s
    have hid := hasDerivAt_id' s
    have h2 := hid.mul hid
    have h4 := (hid.const_mul A).sub (h2.const_mul (B / 2))
    exact h4.congr_deriv (by ring)
  have hF : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (G s) s :=
    fun s hs => (hf s hs).sub (hP s)
  have hG : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt G (h s - (A - B * s)) s :=
    fun s hs => (hg s hs).sub (hQ s)
  have heq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, deriv F =ᶠ[nhds t] G := by
    intro t ht
    exact Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
      (fun s hs => (hF s (Set.Ioo_subset_Icc_self hs)).deriv)
  have hmain := Thomson.scalar_taylor_lower_bound F 0
    (fun t ht => (hF t ht).differentiableAt)
    (fun t ht => ((hG t (Set.Ioo_subset_Icc_self ht)).differentiableAt).congr_of_eventuallyEq
      (heq t ht))
    (by
      rw [(hF 0 (Set.left_mem_Icc.mpr zero_le_one)).deriv]
      show g 0 - (A * 0 - B / 2 * (0 * 0)) = 0
      rw [hg0]
      ring)
    (fun t ht => by
      rw [(heq t ht).deriv_eq, (hG t (Set.Ioo_subset_Icc_self ht)).deriv]
      have := hh t (Set.Ioo_subset_Icc_self ht)
      linarith)
  have e0 : F 0 = f 0 := by
    show f 0 - (A / 2 * (0 * 0) - B / 6 * (0 * 0 * 0)) = f 0
    ring
  have e1 : F 1 = f 1 - (A / 2 - B / 6) := by
    show f 1 - (A / 2 * (1 * 1) - B / 6 * (1 * 1 * 1)) = f 1 - (A / 2 - B / 6)
    ring
  rw [e0, e1] at hmain
  linarith

/-- Growth along the segment from a critical point `zs` to `z`, when the second
derivative along the segment is at least `A - B s`. -/
theorem growth_of_hessian_affine {N : ℕ} (E : SJ) (zs z : Fin N → ℝ) (A B : ℝ)
    (hex : ∀ s ∈ Set.Icc (0 : ℝ) 1, E.Exact N (ext (zs + s • (z - zs))))
    (hpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, A - B * s
      ≤ ∑ i : Fin N, (∑ j : Fin N, E.h (ext (zs + s • (z - zs))) i j * (z - zs) j) * (z - zs) i)
    (hcrit : ∀ i : Fin N, E.g (ext zs) i = 0) :
    E.v (ext zs) + (A / 2 - B / 6) ≤ E.v (ext z) := by
  let fE : ℝ → ℝ := fun s => E.v (ext (zs + s • (z - zs)))
  let gE : ℝ → ℝ := fun s => ∑ i : Fin N, E.g (ext (zs + s • (z - zs))) i * (z - zs) i
  let hE : ℝ → ℝ := fun s =>
    ∑ i : Fin N, (∑ j : Fin N, E.h (ext (zs + s • (z - zs))) i j * (z - zs) j) * (z - zs) i
  have hfd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt fE (gE s) s := by
    intro s hs
    have h := shift_deriv (G := E.v) zs (z - zs) s _ ((hex s hs).1 (ext (z - zs)))
    rw [sum_range_ext] at h
    exact h
  have hgd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt gE (hE s) s := by
    intro s hs
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        HasDerivAt (fun s : ℝ => E.g (ext (zs + s • (z - zs))) i * (z - zs) i)
          ((∑ j : Fin N, E.h (ext (zs + s • (z - zs))) i j * (z - zs) j) * (z - zs) i) s := by
      intro i _
      have h := shift_deriv (G := fun w => E.g w i) zs (z - zs) s _
        ((hex s hs).2.1 (ext (z - zs)) i)
      rw [sum_range_ext] at h
      exact h.mul_const ((z - zs) i)
    have hsum := HasDerivAt.sum hi
    convert hsum using 1
    funext s'
    simp [gE]
  have h0 : zs + (0 : ℝ) • (z - zs) = zs := by
    funext k
    simp
  have h1 : zs + (1 : ℝ) • (z - zs) = z := by
    funext k
    simp
  have hg0 : gE 0 = 0 := by
    simp only [gE, h0]
    exact Finset.sum_eq_zero (fun i _ => by rw [hcrit i, zero_mul])
  have hmain := scalar_cubic_lower fE gE hE A B hfd hgd hg0 (fun s hs => hpos s hs)
  simp only [fE, h0, h1] at hmain
  exact hmain

/-- A point of the segment from `y` (in the cube of radius `r1`) to `x` (in the cube of
radius `r2`) lies in the cube of the interpolated radius. -/
theorem cube_segment_radius {N : ℕ} {c x y : Fin N → ℝ} {r1 r2 s : ℝ}
    (hx : x ∈ ThomsonBoxRoot.closedCube c r2) (hy : y ∈ ThomsonBoxRoot.closedCube c r1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    y + s • (x - y) ∈ ThomsonBoxRoot.closedCube c (r1 + s * (r2 - r1)) := by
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

end

end IJet

#print axioms IJet.weighted_sound
#print axioms IJet.weighted_gershgorin
#print axioms IJet.scalar_cubic_lower
#print axioms IJet.growth_of_hessian_affine
#print axioms IJet.cube_segment_radius
