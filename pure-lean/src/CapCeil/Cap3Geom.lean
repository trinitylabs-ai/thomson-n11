import CapCeil.Cap7Box
import CapCeil.Cap55Win
import census_bridge.HullSupportSites
import census_bridge.ActivePole
import census_bridge.OneLabel

/-! # Active Carathéodory triangle at a covering-radius pole (`Cap3Geom`)

Pure-kernel geometric & algebraic foundation for `ceilings w6..w0` (`0 sorry`, `0 native_decide`,
`0 custom axiom`):
1. `exists_cfg3`: given `p : Configuration 11` on `S²` without collisions and `HasRadius p r` with
   `0 < cos(r°)`, finds a unit pole `y`, a site permutation `σ : Equiv.Perm (Fin 11)` splitting `p`
   into 3 active sites `b : Fin 3 → V3` at exact height `y · b_a = cos(r°)` and 8 ordinary sites
   `o : Fin 8 → V3` at height `≤ cos(r°)`, and convex weights `lam : Fin 3 → ℝ` (`lam ≥ 0`,
   `∑ lam = 1`, `∑ lam_a b_a = cos(r°) • y`).
2. `tri_circumradius`, `tri_barycentric`, `tri_cosine_sum`: pure polynomial/inner-product proofs of
   `det3 = s² · triD`, `0 ≤ 1 + t₂₃ - t₁₂ - t₁₃`, and `0 ≤ 4s² - 1 - (t₁₂ + t₁₃ + t₂₃)` with zero
   trigonometry or angular-box subdivisions. -/

namespace Thomson.Cap3
open Thomson.StarInst (V3 dot3 chd)
open Finset

set_option maxHeartbeats 4000000

structure Cfg3 where
  y : V3
  b : Fin 3 → V3
  o : Fin 8 → V3

/-- `3D` cross product on `V3 = Fin 3 → ℝ`. -/
def cr3 (u v : V3) : V3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

theorem dot3_self_nonneg (u : V3) : 0 ≤ dot3 u u := by
  simp only [dot3, Fin.sum_univ_three]
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem dot3_eq_zero_iff (u : V3) : dot3 u u = 0 ↔ ∀ k : Fin 3, u k = 0 := by
  constructor
  · intro h k
    simp only [dot3, Fin.sum_univ_three] at h
    fin_cases k <;> dsimp <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · intro h
    simp only [dot3, Fin.sum_univ_three, h 0, h 1, h 2]; ring

/-- Squared area polynomial `‖(b₂ - b₁) × (b₃ - b₁)‖²` for three unit vectors with pairwise dots `x, y, z`. -/
def triD (x y z : ℝ) : ℝ :=
  3 - x ^ 2 - y ^ 2 - z ^ 2 - 2 * (x + y + z) + 2 * (x * y + x * z + y * z)

/-- `3 × 3` Gram determinant for three unit vectors with pairwise dots `x, y, z`. -/
def det3 (x y z : ℝ) : ℝ :=
  1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2

theorem tri_circumradius (y b1 b2 b3 : V3) (s : ℝ)
    (hy : dot3 y y = 1) (hb1 : dot3 b1 b1 = 1) (hb2 : dot3 b2 b2 = 1) (hb3 : dot3 b3 b3 = 1)
    (hs1 : dot3 y b1 = s) (hs2 : dot3 y b2 = s) (hs3 : dot3 y b3 = s) :
    det3 (dot3 b1 b2) (dot3 b1 b3) (dot3 b2 b3) =
      s ^ 2 * triD (dot3 b1 b2) (dot3 b1 b3) (dot3 b2 b3) := by
  let w : V3 := cr3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k)
  have hc0 : cr3 y w 0 = (dot3 y b3 - dot3 y b1) * (b2 0 - b1 0) -
      (dot3 y b2 - dot3 y b1) * (b3 0 - b1 0) := by
    simp only [w, cr3, dot3, Fin.sum_univ_three]; ring
  have hc1 : cr3 y w 1 = (dot3 y b3 - dot3 y b1) * (b2 1 - b1 1) -
      (dot3 y b2 - dot3 y b1) * (b3 1 - b1 1) := by
    simp only [w, cr3, dot3, Fin.sum_univ_three]; ring
  have hc2 : cr3 y w 2 = (dot3 y b3 - dot3 y b1) * (b2 2 - b1 2) -
      (dot3 y b2 - dot3 y b1) * (b3 2 - b1 2) := by
    simp only [w, cr3, dot3, Fin.sum_univ_three]; ring
  rw [hs1, hs2, hs3] at hc0 hc1 hc2
  have hlag1 : dot3 y y * dot3 w w - (dot3 y w) ^ 2 =
      (cr3 y w 0) ^ 2 + (cr3 y w 1) ^ 2 + (cr3 y w 2) ^ 2 := by
    simp only [cr3, dot3, Fin.sum_univ_three]; ring
  have hlag2 : dot3 y y * dot3 b1 w - dot3 y b1 * dot3 y w =
      cr3 y b1 0 * cr3 y w 0 + cr3 y b1 1 * cr3 y w 1 + cr3 y b1 2 * cr3 y w 2 := by
    simp only [cr3, dot3, Fin.sum_univ_three]; ring
  have hww : dot3 w w = (dot3 y w) ^ 2 := by
    rw [hy, hc0, hc1, hc2] at hlag1; linarith
  have hbw : dot3 b1 w = s * dot3 y w := by
    rw [hy, hs1, hc0, hc1, hc2] at hlag2; linarith
  have hdet_gram : det3 (dot3 b1 b2) (dot3 b1 b3) (dot3 b2 b3) = (dot3 b1 w) ^ 2 := by
    dsimp only [w, det3]
    simp only [cr3, dot3, Fin.sum_univ_three] at hb1 hb2 hb3 ⊢
    have eB : (b1 0 * (b2 1 * b3 2 - b2 2 * b3 1) + b1 1 * (b2 2 * b3 0 - b2 0 * b3 2) +
        b1 2 * (b2 0 * b3 1 - b2 1 * b3 0)) ^ 2 =
        (b1 0 * b1 0 + b1 1 * b1 1 + b1 2 * b1 2) *
          (b2 0 * b2 0 + b2 1 * b2 1 + b2 2 * b2 2) *
          (b3 0 * b3 0 + b3 1 * b3 1 + b3 2 * b3 2) +
        2 * (b1 0 * b2 0 + b1 1 * b2 1 + b1 2 * b2 2) * (b1 0 * b3 0 + b1 1 * b3 1 + b1 2 * b3 2) *
            (b2 0 * b3 0 + b2 1 * b3 1 + b2 2 * b3 2) -
        (b1 0 * b1 0 + b1 1 * b1 1 + b1 2 * b1 2) * (b2 0 * b3 0 + b2 1 * b3 1 + b2 2 * b3 2) ^ 2 -
        (b2 0 * b2 0 + b2 1 * b2 1 + b2 2 * b2 2) * (b1 0 * b3 0 + b1 1 * b3 1 + b1 2 * b3 2) ^ 2 -
        (b3 0 * b3 0 + b3 1 * b3 1 + b3 2 * b3 2) * (b1 0 * b2 0 + b1 1 * b2 1 + b1 2 * b2 2) ^ 2 := by ring
    have ew : (b1 0 * ((b2 1 - b1 1) * (b3 2 - b1 2) - (b2 2 - b1 2) * (b3 1 - b1 1)) +
        b1 1 * ((b2 2 - b1 2) * (b3 0 - b1 0) - (b2 0 - b1 0) * (b3 2 - b1 2)) +
        b1 2 * ((b2 0 - b1 0) * (b3 1 - b1 1) - (b2 1 - b1 1) * (b3 0 - b1 0))) =
        b1 0 * (b2 1 * b3 2 - b2 2 * b3 1) + b1 1 * (b2 2 * b3 0 - b2 0 * b3 2) +
        b1 2 * (b2 0 * b3 1 - b2 1 * b3 0) := by ring
    rw [ew, eB, hb1, hb2, hb3]; ring
  have htri_gram : triD (dot3 b1 b2) (dot3 b1 b3) (dot3 b2 b3) = dot3 w w := by
    dsimp only [w, triD]
    have eL : dot3 (cr3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k))
        (cr3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k)) =
        dot3 (fun k => b2 k - b1 k) (fun k => b2 k - b1 k) *
          dot3 (fun k => b3 k - b1 k) (fun k => b3 k - b1 k) -
        (dot3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k)) ^ 2 := by
      simp only [cr3, dot3, Fin.sum_univ_three]; ring
    have d12 : dot3 (fun k => b2 k - b1 k) (fun k => b2 k - b1 k) = 2 - 2 * dot3 b1 b2 := by
      simp only [dot3, Fin.sum_univ_three] at hb1 hb2 ⊢; linear_combination hb1 + hb2
    have d13 : dot3 (fun k => b3 k - b1 k) (fun k => b3 k - b1 k) = 2 - 2 * dot3 b1 b3 := by
      simp only [dot3, Fin.sum_univ_three] at hb1 hb3 ⊢; linear_combination hb1 + hb3
    have d23 : dot3 (fun k => b2 k - b1 k) (fun k => b3 k - b1 k) =
        1 - dot3 b1 b2 - dot3 b1 b3 + dot3 b2 b3 := by
      simp only [dot3, Fin.sum_univ_three] at hb1 ⊢; linear_combination hb1
    rw [eL, d12, d13, d23]; ring
  rw [hdet_gram, htri_gram, hbw, hww]; ring

/-- Barycentric / non-obtuse triangle inequality `0 ≤ 1 + t₂₃ - t₁₂ - t₁₃` for an active enclosing triple. -/
theorem tri_barycentric (y b1 b2 b3 : V3) (s l1 l2 l3 : ℝ)
    (hy : dot3 y y = 1) (hb1 : dot3 b1 b1 = 1) (hb2 : dot3 b2 b2 = 1) (hb3 : dot3 b3 b3 = 1)
    (hs1 : dot3 y b1 = s) (hs2 : dot3 y b2 = s) (hs3 : dot3 y b3 = s)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hlsum : l1 + l2 + l3 = 1)
    (hcomb : ∀ k : Fin 3, l1 * b1 k + l2 * b2 k + l3 * b3 k = s * y k) :
    0 ≤ 1 + dot3 b2 b3 - dot3 b1 b2 - dot3 b1 b3 := by
  let u1 : V3 := fun k => b1 k - s * y k
  let u2 : V3 := fun k => b2 k - s * y k
  let u3 : V3 := fun k => b3 k - s * y k
  have hu1 : dot3 u1 u1 = 1 - s ^ 2 := by
    simp only [u1, dot3, Fin.sum_univ_three] at hy hb1 hs1 ⊢
    linear_combination hb1 - 2 * s * hs1 + s ^ 2 * hy
  have hu2 : dot3 u2 u2 = 1 - s ^ 2 := by
    simp only [u2, dot3, Fin.sum_univ_three] at hy hb2 hs2 ⊢
    linear_combination hb2 - 2 * s * hs2 + s ^ 2 * hy
  have hu3 : dot3 u3 u3 = 1 - s ^ 2 := by
    simp only [u3, dot3, Fin.sum_univ_three] at hy hb3 hs3 ⊢
    linear_combination hb3 - 2 * s * hs3 + s ^ 2 * hy
  have hu12 : dot3 u1 u2 = dot3 b1 b2 - s ^ 2 := by
    simp only [u1, u2, dot3, Fin.sum_univ_three] at hy hs1 hs2 ⊢
    linear_combination -s * hs1 - s * hs2 + s ^ 2 * hy
  have hu13 : dot3 u1 u3 = dot3 b1 b3 - s ^ 2 := by
    simp only [u1, u3, dot3, Fin.sum_univ_three] at hy hs1 hs3 ⊢
    linear_combination -s * hs1 - s * hs3 + s ^ 2 * hy
  have hu23 : dot3 u2 u3 = dot3 b2 b3 - s ^ 2 := by
    simp only [u2, u3, dot3, Fin.sum_univ_three] at hy hs2 hs3 ⊢
    linear_combination -s * hs2 - s * hs3 + s ^ 2 * hy
  have huc : ∀ k : Fin 3, l1 * u1 k + l2 * u2 k + l3 * u3 k = 0 := by
    intro k; dsimp only [u1, u2, u3]; linear_combination hcomb k + (-s * y k) * hlsum
  have hsum23 : 0 ≤ (1 - s ^ 2) + dot3 u2 u3 := by
    have hnn := dot3_self_nonneg (fun k => u2 k + u3 k)
    have hid : dot3 (fun k => u2 k + u3 k) (fun k => u2 k + u3 k) =
        dot3 u2 u2 + dot3 u3 u3 + 2 * dot3 u2 u3 := by
      simp only [dot3, Fin.sum_univ_three]; ring
    rw [hid, hu2, hu3] at hnn; linarith
  have hgoal_eq : 1 + dot3 b2 b3 - dot3 b1 b2 - dot3 b1 b3 =
      (1 - s ^ 2) + dot3 u2 u3 - dot3 u1 u2 - dot3 u1 u3 := by linarith
  rw [hgoal_eq]
  by_cases hp1 : 0 < l1
  · have hdot : l1 * (dot3 u1 u2 + dot3 u1 u3) + l2 * (dot3 u2 u2 + dot3 u2 u3) +
        l3 * (dot3 u2 u3 + dot3 u3 u3) = 0 := by
      simp only [dot3, Fin.sum_univ_three]
      linear_combination (u2 0 + u3 0) * huc 0 + (u2 1 + u3 1) * huc 1 + (u2 2 + u3 2) * huc 2
    rw [hu2, hu3] at hdot
    have hmul : l1 * ((1 - s ^ 2) + dot3 u2 u3 - dot3 u1 u2 - dot3 u1 u3) =
        (1 - s ^ 2) + dot3 u2 u3 := by
      linear_combination -hdot + ((1 - s ^ 2) + dot3 u2 u3) * hlsum
    nlinarith
  · have hl10 : l1 = 0 := le_antisymm (not_lt.mp hp1) hl1
    have hnorm0 : l2 ^ 2 * dot3 u2 u2 + l3 ^ 2 * dot3 u3 u3 + 2 * l2 * l3 * dot3 u2 u3 = 0 := by
      have e : dot3 (fun k => l2 * u2 k + l3 * u3 k) (fun k => l2 * u2 k + l3 * u3 k) = 0 := by
        rw [dot3_eq_zero_iff]; intro k; have := huc k; rw [hl10] at this; linarith
      have hid : dot3 (fun k => l2 * u2 k + l3 * u3 k) (fun k => l2 * u2 k + l3 * u3 k) =
          l2 ^ 2 * dot3 u2 u2 + l3 ^ 2 * dot3 u3 u3 + 2 * l2 * l3 * dot3 u2 u3 := by
        simp only [dot3, Fin.sum_univ_three]; ring
      linarith
    rw [hu2, hu3] at hnorm0
    have hsplit0 : (l2 - l3) ^ 2 * (1 - s ^ 2) + 2 * l2 * l3 * ((1 - s ^ 2) + dot3 u2 u3) = 0 := by
      linarith
    have hr_nn : 0 ≤ 1 - s ^ 2 := by rw [← hu1]; exact dot3_self_nonneg u1
    by_cases hr0 : 1 - s ^ 2 = 0
    · have hu1z := (dot3_eq_zero_iff u1).mp (hu1.trans hr0)
      have hu2z := (dot3_eq_zero_iff u2).mp (hu2.trans hr0)
      have hu3z := (dot3_eq_zero_iff u3).mp (hu3.trans hr0)
      have z12 : dot3 u1 u2 = 0 := by simp [dot3, Fin.sum_univ_three, hu1z 0, hu1z 1, hu1z 2]
      have z13 : dot3 u1 u3 = 0 := by simp [dot3, Fin.sum_univ_three, hu1z 0, hu1z 1, hu1z 2]
      have z23 : dot3 u2 u3 = 0 := by simp [dot3, Fin.sum_univ_three, hu2z 0, hu2z 1, hu2z 2]
      linarith
    · have hr_pos : 0 < 1 - s ^ 2 := lt_of_le_of_ne hr_nn (Ne.symm hr0)
      have ht1 : 0 ≤ (l2 - l3) ^ 2 * (1 - s ^ 2) := mul_nonneg (sq_nonneg _) hr_nn
      have ht2 : 0 ≤ 2 * l2 * l3 * ((1 - s ^ 2) + dot3 u2 u3) := by positivity
      have hdiff0 : (l2 - l3) ^ 2 * (1 - s ^ 2) = 0 := by linarith
      have hl23 : l2 = l3 := by
        have : (l2 - l3) ^ 2 = 0 := (mul_eq_zero.mp hdiff0).resolve_right hr0
        linarith [sq_eq_zero_iff.mp this]
      have hl2_half : l2 = 1 / 2 := by linarith
      have hanti : ∀ k : Fin 3, u2 k + u3 k = 0 := by
        intro k; have := huc k; rw [hl10, ← hl23, hl2_half] at this; linarith
      have h123 : dot3 u1 u2 + dot3 u1 u3 = 0 := by
        have : dot3 u1 u2 + dot3 u1 u3 = dot3 u1 (fun k => u2 k + u3 k) := by
          simp only [dot3, Fin.sum_univ_three]; ring
        rw [this]; simp [dot3, Fin.sum_univ_three, hanti 0, hanti 1, hanti 2]
      linarith

/-- Enclosing cosine-sum inequality `0 ≤ 4s² - 1 - (t₁₂ + t₁₃ + t₂₃)` for an active enclosing triple. -/
theorem tri_cosine_sum (y b1 b2 b3 : V3) (s l1 l2 l3 : ℝ)
    (hy : dot3 y y = 1) (hb1 : dot3 b1 b1 = 1) (hb2 : dot3 b2 b2 = 1) (hb3 : dot3 b3 b3 = 1)
    (hs1 : dot3 y b1 = s) (hs2 : dot3 y b2 = s) (hs3 : dot3 y b3 = s)
    (hl1 : 0 ≤ l1) (hl2 : 0 ≤ l2) (hl3 : 0 ≤ l3) (hlsum : l1 + l2 + l3 = 1)
    (hcomb : ∀ k : Fin 3, l1 * b1 k + l2 * b2 k + l3 * b3 k = s * y k) :
    0 ≤ 4 * s ^ 2 - 1 - (dot3 b1 b2 + dot3 b1 b3 + dot3 b2 b3) := by
  let u1 : V3 := fun k => b1 k - s * y k
  let u2 : V3 := fun k => b2 k - s * y k
  let u3 : V3 := fun k => b3 k - s * y k
  have hu1 : dot3 u1 u1 = 1 - s ^ 2 := by
    simp only [u1, dot3, Fin.sum_univ_three] at hy hb1 hs1 ⊢
    linear_combination hb1 - 2 * s * hs1 + s ^ 2 * hy
  have hu2 : dot3 u2 u2 = 1 - s ^ 2 := by
    simp only [u2, dot3, Fin.sum_univ_three] at hy hb2 hs2 ⊢
    linear_combination hb2 - 2 * s * hs2 + s ^ 2 * hy
  have hu3 : dot3 u3 u3 = 1 - s ^ 2 := by
    simp only [u3, dot3, Fin.sum_univ_three] at hy hb3 hs3 ⊢
    linear_combination hb3 - 2 * s * hs3 + s ^ 2 * hy
  have hu12 : dot3 u1 u2 = dot3 b1 b2 - s ^ 2 := by
    simp only [u1, u2, dot3, Fin.sum_univ_three] at hy hs1 hs2 ⊢
    linear_combination -s * hs1 - s * hs2 + s ^ 2 * hy
  have hu13 : dot3 u1 u3 = dot3 b1 b3 - s ^ 2 := by
    simp only [u1, u3, dot3, Fin.sum_univ_three] at hy hs1 hs3 ⊢
    linear_combination -s * hs1 - s * hs3 + s ^ 2 * hy
  have hu23 : dot3 u2 u3 = dot3 b2 b3 - s ^ 2 := by
    simp only [u2, u3, dot3, Fin.sum_univ_three] at hy hs2 hs3 ⊢
    linear_combination -s * hs2 - s * hs3 + s ^ 2 * hy
  have huc : ∀ k : Fin 3, l1 * u1 k + l2 * u2 k + l3 * u3 k = 0 := by
    intro k; dsimp only [u1, u2, u3]; linear_combination hcomb k + (-s * y k) * hlsum
  have hgoal_eq : 4 * s ^ 2 - 1 - (dot3 b1 b2 + dot3 b1 b3 + dot3 b2 b3) =
      -((1 - s ^ 2) + dot3 u1 u2 + dot3 u1 u3 + dot3 u2 u3) := by linarith
  rw [hgoal_eq]
  have hr_nn : 0 ≤ 1 - s ^ 2 := by rw [← hu1]; exact dot3_self_nonneg u1
  by_cases hr0 : 1 - s ^ 2 = 0
  · have hu1z := (dot3_eq_zero_iff u1).mp (hu1.trans hr0)
    have hu2z := (dot3_eq_zero_iff u2).mp (hu2.trans hr0)
    have z12 : dot3 u1 u2 = 0 := by simp [dot3, Fin.sum_univ_three, hu1z 0, hu1z 1, hu1z 2]
    have z13 : dot3 u1 u3 = 0 := by simp [dot3, Fin.sum_univ_three, hu1z 0, hu1z 1, hu1z 2]
    have z23 : dot3 u2 u3 = 0 := by simp [dot3, Fin.sum_univ_three, hu2z 0, hu2z 1, hu2z 2]
    linarith
  have hr_pos : 0 < 1 - s ^ 2 := lt_of_le_of_ne hr_nn (Ne.symm hr0)
  have e1 : 2 * l2 * l3 * dot3 u2 u3 = (l1 ^ 2 - l2 ^ 2 - l3 ^ 2) * (1 - s ^ 2) := by
    have eq0 : dot3 (fun k => l2 * u2 k + l3 * u3 k) (fun k => l2 * u2 k + l3 * u3 k) =
        dot3 (fun k => -l1 * u1 k) (fun k => -l1 * u1 k) := by
      congr 1 <;> funext k <;> linarith [huc k]
    have hL : dot3 (fun k => l2 * u2 k + l3 * u3 k) (fun k => l2 * u2 k + l3 * u3 k) =
        l2 ^ 2 * dot3 u2 u2 + l3 ^ 2 * dot3 u3 u3 + 2 * l2 * l3 * dot3 u2 u3 := by
      simp only [dot3, Fin.sum_univ_three]; ring
    have hR : dot3 (fun k => -l1 * u1 k) (fun k => -l1 * u1 k) = l1 ^ 2 * dot3 u1 u1 := by
      simp only [dot3, Fin.sum_univ_three]; ring
    rw [hL, hR, hu1, hu2, hu3] at eq0; linarith
  have e2 : 2 * l1 * l3 * dot3 u1 u3 = (l2 ^ 2 - l1 ^ 2 - l3 ^ 2) * (1 - s ^ 2) := by
    have eq0 : dot3 (fun k => l1 * u1 k + l3 * u3 k) (fun k => l1 * u1 k + l3 * u3 k) =
        dot3 (fun k => -l2 * u2 k) (fun k => -l2 * u2 k) := by
      congr 1 <;> funext k <;> linarith [huc k]
    have hL : dot3 (fun k => l1 * u1 k + l3 * u3 k) (fun k => l1 * u1 k + l3 * u3 k) =
        l1 ^ 2 * dot3 u1 u1 + l3 ^ 2 * dot3 u3 u3 + 2 * l1 * l3 * dot3 u1 u3 := by
      simp only [dot3, Fin.sum_univ_three]; ring
    have hR : dot3 (fun k => -l2 * u2 k) (fun k => -l2 * u2 k) = l2 ^ 2 * dot3 u2 u2 := by
      simp only [dot3, Fin.sum_univ_three]; ring
    rw [hL, hR, hu1, hu2, hu3] at eq0; linarith
  have e3 : 2 * l1 * l2 * dot3 u1 u2 = (l3 ^ 2 - l1 ^ 2 - l2 ^ 2) * (1 - s ^ 2) := by
    have eq0 : dot3 (fun k => l1 * u1 k + l2 * u2 k) (fun k => l1 * u1 k + l2 * u2 k) =
        dot3 (fun k => -l3 * u3 k) (fun k => -l3 * u3 k) := by
      congr 1 <;> funext k <;> linarith [huc k]
    have hL : dot3 (fun k => l1 * u1 k + l2 * u2 k) (fun k => l1 * u1 k + l2 * u2 k) =
        l1 ^ 2 * dot3 u1 u1 + l2 ^ 2 * dot3 u2 u2 + 2 * l1 * l2 * dot3 u1 u2 := by
      simp only [dot3, Fin.sum_univ_three]; ring
    have hR : dot3 (fun k => -l3 * u3 k) (fun k => -l3 * u3 k) = l3 ^ 2 * dot3 u3 u3 := by
      simp only [dot3, Fin.sum_univ_three]; ring
    rw [hL, hR, hu1, hu2, hu3] at eq0; linarith
  have hle_u23 : dot3 u2 u3 ≤ 1 - s ^ 2 := by
    have hnn := dot3_self_nonneg (fun k => u2 k - u3 k)
    have hid : dot3 (fun k => u2 k - u3 k) (fun k => u2 k - u3 k) =
        dot3 u2 u2 + dot3 u3 u3 - 2 * dot3 u2 u3 := by simp only [dot3, Fin.sum_univ_three]; ring
    rw [hid, hu2, hu3] at hnn; linarith
  have hle_u13 : dot3 u1 u3 ≤ 1 - s ^ 2 := by
    have hnn := dot3_self_nonneg (fun k => u1 k - u3 k)
    have hid : dot3 (fun k => u1 k - u3 k) (fun k => u1 k - u3 k) =
        dot3 u1 u1 + dot3 u3 u3 - 2 * dot3 u1 u3 := by simp only [dot3, Fin.sum_univ_three]; ring
    rw [hid, hu1, hu3] at hnn; linarith
  have hle_u12 : dot3 u1 u2 ≤ 1 - s ^ 2 := by
    have hnn := dot3_self_nonneg (fun k => u1 k - u2 k)
    have hid : dot3 (fun k => u1 k - u2 k) (fun k => u1 k - u2 k) =
        dot3 u1 u1 + dot3 u2 u2 - 2 * dot3 u1 u2 := by simp only [dot3, Fin.sum_univ_three]; ring
    rw [hid, hu1, hu2] at hnn; linarith
  have hbnd1 : 2 * l1 ≤ 1 := by
    have h1 : 2 * l2 * l3 * dot3 u2 u3 ≤ 2 * l2 * l3 * (1 - s ^ 2) :=
      mul_le_mul_of_nonneg_left hle_u23 (by positivity)
    rw [e1] at h1
    have hfac : (l1 ^ 2 - l2 ^ 2 - l3 ^ 2) * (1 - s ^ 2) - 2 * l2 * l3 * (1 - s ^ 2) =
        (2 * l1 - 1) * (1 - s ^ 2) := by
      linear_combination (l1 - l2 - l3 - 1) * (1 - s ^ 2) * hlsum
    have h2 : (2 * l1 - 1) * (1 - s ^ 2) ≤ 0 := by linarith
    have h3 : 2 * l1 - 1 ≤ 0 := nonpos_of_mul_nonpos_left h2 hr_pos
    linarith
  have hbnd2 : 2 * l2 ≤ 1 := by
    have h1 : 2 * l1 * l3 * dot3 u1 u3 ≤ 2 * l1 * l3 * (1 - s ^ 2) :=
      mul_le_mul_of_nonneg_left hle_u13 (by positivity)
    rw [e2] at h1
    have hfac : (l2 ^ 2 - l1 ^ 2 - l3 ^ 2) * (1 - s ^ 2) - 2 * l1 * l3 * (1 - s ^ 2) =
        (2 * l2 - 1) * (1 - s ^ 2) := by
      linear_combination (l2 - l1 - l3 - 1) * (1 - s ^ 2) * hlsum
    have h2 : (2 * l2 - 1) * (1 - s ^ 2) ≤ 0 := by linarith
    have h3 : 2 * l2 - 1 ≤ 0 := nonpos_of_mul_nonpos_left h2 hr_pos
    linarith
  have hbnd3 : 2 * l3 ≤ 1 := by
    have h1 : 2 * l1 * l2 * dot3 u1 u2 ≤ 2 * l1 * l2 * (1 - s ^ 2) :=
      mul_le_mul_of_nonneg_left hle_u12 (by positivity)
    rw [e3] at h1
    have hfac : (l3 ^ 2 - l1 ^ 2 - l2 ^ 2) * (1 - s ^ 2) - 2 * l1 * l2 * (1 - s ^ 2) =
        (2 * l3 - 1) * (1 - s ^ 2) := by
      linear_combination (l3 - l1 - l2 - 1) * (1 - s ^ 2) * hlsum
    have h2 : (2 * l3 - 1) * (1 - s ^ 2) ≤ 0 := by linarith
    have h3 : 2 * l3 - 1 ≤ 0 := nonpos_of_mul_nonpos_left h2 hr_pos
    linarith
  -- Degenerate cases where one weight is 0: the other two weights equal 1/2 and their vectors sum to 0
  by_cases hz1 : l1 = 0
  · have hl2_half : l2 = 1 / 2 := by linarith
    have hl3_half : l3 = 1 / 2 := by linarith
    have hanti : ∀ k : Fin 3, u2 k + u3 k = 0 := by
      intro k; have := huc k; rw [hz1, hl2_half, hl3_half] at this; linarith
    have h123 : dot3 u1 u2 + dot3 u1 u3 = 0 := by
      have : dot3 u1 u2 + dot3 u1 u3 = dot3 u1 (fun k => u2 k + u3 k) := by
        simp only [dot3, Fin.sum_univ_three]; ring
      rw [this]; simp [dot3, Fin.sum_univ_three, hanti 0, hanti 1, hanti 2]
    have h23 : (1 - s ^ 2) + dot3 u2 u3 = 0 := by
      rw [hl2_half, hl3_half, hz1] at e1; nlinarith
    linarith
  by_cases hz2 : l2 = 0
  · have hl1_half : l1 = 1 / 2 := by linarith
    have hl3_half : l3 = 1 / 2 := by linarith
    have hanti : ∀ k : Fin 3, u1 k + u3 k = 0 := by
      intro k; have := huc k; rw [hz2, hl1_half, hl3_half] at this; linarith
    have h213 : dot3 u1 u2 + dot3 u2 u3 = 0 := by
      have : dot3 u1 u2 + dot3 u2 u3 = dot3 u2 (fun k => u1 k + u3 k) := by
        simp only [dot3, Fin.sum_univ_three]; ring
      rw [this]; simp [dot3, Fin.sum_univ_three, hanti 0, hanti 1, hanti 2]
    have h13 : (1 - s ^ 2) + dot3 u1 u3 = 0 := by
      rw [hl1_half, hl3_half, hz2] at e2; nlinarith
    linarith
  by_cases hz3 : l3 = 0
  · have hl1_half : l1 = 1 / 2 := by linarith
    have hl2_half : l2 = 1 / 2 := by linarith
    have hanti : ∀ k : Fin 3, u1 k + u2 k = 0 := by
      intro k; have := huc k; rw [hz3, hl1_half, hl2_half] at this; linarith
    have h312 : dot3 u1 u3 + dot3 u2 u3 = 0 := by
      have : dot3 u1 u3 + dot3 u2 u3 = dot3 u3 (fun k => u1 k + u2 k) := by
        simp only [dot3, Fin.sum_univ_three]; ring
      rw [this]; simp [dot3, Fin.sum_univ_three, hanti 0, hanti 1, hanti 2]
    have h12 : (1 - s ^ 2) + dot3 u1 u2 = 0 := by
      rw [hl1_half, hl2_half, hz3] at e3; nlinarith
    linarith
  -- Strictly positive weights: use the exact cubic identity -(2 l1 l2 l3)(...) = (1-2l1)(1-2l2)(1-2l3)(1-s^2) ≥ 0
  have hp1 : 0 < l1 := lt_of_le_of_ne hl1 (Ne.symm hz1)
  have hp2 : 0 < l2 := lt_of_le_of_ne hl2 (Ne.symm hz2)
  have hp3 : 0 < l3 := lt_of_le_of_ne hl3 (Ne.symm hz3)
  have hcubic : 2 * l1 * l2 * l3 * (-((1 - s ^ 2) + dot3 u1 u2 + dot3 u1 u3 + dot3 u2 u3)) =
      (1 - 2 * l1) * (1 - 2 * l2) * (1 - 2 * l3) * (1 - s ^ 2) := by
    have hstep : 2 * l1 * l2 * l3 * (-((1 - s ^ 2) + dot3 u1 u2 + dot3 u1 u3 + dot3 u2 u3)) =
        (-2 * l1 * l2 * l3 - l1 * (l1 ^ 2 - l2 ^ 2 - l3 ^ 2) - l2 * (l2 ^ 2 - l1 ^ 2 - l3 ^ 2) -
          l3 * (l3 ^ 2 - l1 ^ 2 - l2 ^ 2)) * (1 - s ^ 2) := by
      linear_combination -l1 * e1 - l2 * e2 - l3 * e3
    rw [hstep]
    have hl3_eq : l3 = 1 - l1 - l2 := by linarith
    rw [hl3_eq]
    ring
  have hprod_pos : 0 < 2 * l1 * l2 * l3 := by positivity
  have hrhs_nn : 0 ≤ (1 - 2 * l1) * (1 - 2 * l2) * (1 - 2 * l3) * (1 - s ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hr_nn
  rw [← hcubic] at hrhs_nn
  exact nonneg_of_mul_nonneg_right hrhs_nn hprod_pos

/-- Unit vector orthogonal to two given vectors `y` and `x` when `dot3 y y = 1`. -/
theorem exists_unit_perp2 (y x : V3) (hy : dot3 y y = 1) :
    ∃ v : V3, dot3 v v = 1 ∧ dot3 y v = 0 ∧ dot3 x v = 0 := by
  let s := dot3 y x
  have hs_def : dot3 y x = s := rfl
  let u : V3 := fun k => x k - s * y k
  have hyu : dot3 y u = 0 := by
    simp only [u, dot3, Fin.sum_univ_three] at hy hs_def ⊢
    linear_combination hs_def - s * hy
  by_cases hu0 : dot3 u u = 0
  · have huz := (dot3_eq_zero_iff u).mp hu0
    have hxs : ∀ k, x k = s * y k := fun k => by linarith [huz k]
    obtain ⟨A, hA, hρ⟩ := Thomson.CapHigh.exists_axis y hy
    let t := dot3 y A
    have ht_def : dot3 y A = t := rfl
    let w : V3 := fun k => A k - t * y k
    have hww : dot3 w w = 1 - t ^ 2 := by
      simp only [w, dot3, Fin.sum_univ_three] at hy hA ht_def ⊢
      linear_combination hA - 2 * t * ht_def + t ^ 2 * hy
    have hwpos : 0 < dot3 w w := by rw [hww]; exact hρ
    let n := Real.sqrt (dot3 w w)
    have hn2 : n ^ 2 = dot3 w w := Real.sq_sqrt hwpos.le
    have hn0 : 0 < n := Real.sqrt_pos.mpr hwpos
    have hyw : dot3 y w = 0 := by
      simp only [w, dot3, Fin.sum_univ_three] at hy ht_def ⊢
      linear_combination ht_def - t * hy
    have hxw : dot3 x w = 0 := by
      simp only [dot3, Fin.sum_univ_three, hxs 0, hxs 1, hxs 2] at hyw ⊢
      linear_combination s * hyw
    refine ⟨fun k => w k / n, ?_, ?_, ?_⟩
    · simp only [dot3, Fin.sum_univ_three] at hn2 ⊢; field_simp; linarith
    · simp only [dot3, Fin.sum_univ_three] at hyw ⊢; field_simp; linarith
    · simp only [dot3, Fin.sum_univ_three] at hxw ⊢; field_simp; linarith
  · have hupos : 0 < dot3 u u := lt_of_le_of_ne (dot3_self_nonneg u) (Ne.symm hu0)
    let w : V3 := cr3 y u
    have hww : dot3 w w = dot3 u u := by
      have hlag : dot3 w w = dot3 y y * dot3 u u - (dot3 y u) ^ 2 := by
        simp only [w, cr3, dot3, Fin.sum_univ_three]; ring
      rw [hlag, hy, hyu]; ring
    have hwpos : 0 < dot3 w w := by rw [hww]; exact hupos
    let n := Real.sqrt (dot3 w w)
    have hn2 : n ^ 2 = dot3 w w := Real.sq_sqrt hwpos.le
    have hn0 : 0 < n := Real.sqrt_pos.mpr hwpos
    have hyw : dot3 y w = 0 := by
      simp only [w, cr3, dot3, Fin.sum_univ_three]; ring
    have huw : dot3 u w = 0 := by
      simp only [w, cr3, dot3, Fin.sum_univ_three]; ring
    have hxw : dot3 x w = 0 := by
      have : dot3 x w = dot3 u w + s * dot3 y w := by
        simp only [u, dot3, Fin.sum_univ_three]; ring
      rw [this, huw, hyw]; ring
    refine ⟨fun k => w k / n, ?_, ?_, ?_⟩
    · simp only [dot3, Fin.sum_univ_three] at hn2 ⊢; field_simp; linarith
    · simp only [dot3, Fin.sum_univ_three] at hyw ⊢; field_simp; linarith
    · simp only [dot3, Fin.sum_univ_three] at hxw ⊢; field_simp; linarith

/-- Existence of a permutation `σ : Equiv.Perm (Fin 11)` placing 3 enclosing active sites at `0..2`
and 8 ordinary sites at `3..10`. -/
theorem exists_active_perm (p : Thomson.Configuration 11) (hs : Thomson.OnUnitSphere p)
    {r : ℝ} (hr : Thomson.CoveringRadius.HasRadius p r)
    (hs0 : 0 < Real.cos (r * Real.pi / 180)) :
    ∃ (y : V3) (σ : Equiv.Perm (Fin 11)) (lam : Fin 3 → ℝ),
      dot3 y y = 1 ∧
      (∀ i : Fin 11, dot3 y (p (σ i)) ≤ Real.cos (r * Real.pi / 180)) ∧
      (∀ a : Fin 3, dot3 y (p (σ (Fin.castAdd 8 a))) = Real.cos (r * Real.pi / 180)) ∧
      (∀ a : Fin 3, 0 ≤ lam a) ∧ (∑ a : Fin 3, lam a = 1) ∧
      (∀ k : Fin 3, ∑ a : Fin 3, lam a * p (σ (Fin.castAdd 8 a)) k =
        Real.cos (r * Real.pi / 180) * y k) := by
  classical
  let s := Real.cos (r * Real.pi / 180)
  have ⟨_, _, hbest, y, hy, hatt⟩ := hr
  -- Step 1: At least 3 distinct active sites exist in A = {i | dot y (p i) = s}.
  let A : Finset (Fin 11) := univ.filter (fun i => Thomson.dot y (p i) = s)
  have h3A : 3 ≤ A.card := by
    obtain ⟨i0, hi0_ge⟩ := hbest y hy
    have hi0 : Thomson.dot y (p i0) = s := le_antisymm (hatt i0) hi0_ge
    obtain ⟨v1, hv1, hyv1, hxv1⟩ := exists_unit_perp2 y (p i0) hy
    have hpos1 := Thomson.CoveringRadius.positive_active_projection p hs y v1 s hs0 hy hv1 hyv1 hatt hbest
    obtain ⟨i1, hi1, hdv1⟩ := hpos1
    let nv1 : V3 := fun k => -v1 k
    have hnv1 : Thomson.dot nv1 nv1 = 1 := by
      simp only [nv1, Thomson.dot, dot3, Fin.sum_univ_three] at hv1 ⊢; linarith
    have hynv1 : Thomson.dot y nv1 = 0 := by
      simp only [nv1, Thomson.dot, dot3, Fin.sum_univ_three] at hyv1 ⊢; linarith
    have hpos2 := Thomson.CoveringRadius.positive_active_projection p hs y nv1 s hs0 hy hnv1 hynv1 hatt hbest
    obtain ⟨i2, hi2, hdnv1⟩ := hpos2
    have hdv0 : Thomson.dot v1 (p i0) = 0 := by
      simp only [Thomson.dot, dot3, Fin.sum_univ_three] at hxv1 ⊢; linarith
    have hdv2 : Thomson.dot v1 (p i2) < 0 := by
      simp only [nv1, Thomson.dot, Fin.sum_univ_three] at hdnv1 ⊢; linarith
    have h01 : i0 ≠ i1 := fun h => by subst h; linarith
    have h02 : i0 ≠ i2 := fun h => by subst h; linarith
    have h12 : i1 ≠ i2 := fun h => by subst h; linarith
    have hsub : ({i0, i1, i2} : Finset (Fin 11)) ⊆ A := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard3 : ({i0, i1, i2} : Finset (Fin 11)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
          Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    exact hcard3 ▸ Finset.card_le_card hsub
  -- Step 2: Carathéodory active simplex t of size ≤ 3 containing s • y
  obtain ⟨t, ht_ne, ht_card, ht_mem, _, hconv⟩ :=
    Thomson.DelaunayHandoff.ActualSites.cap_center_in_three_site_hull p hr hs0.le y hy hatt
  let idxOf : {v // v ∈ t} → Fin 11 := fun v => Classical.choose (ht_mem v.1 v.2)
  have hidx_eq : ∀ v : {v // v ∈ t}, WithLp.toLp 2 (p (idxOf v)) = v.1 :=
    fun v => (Classical.choose_spec (ht_mem v.1 v.2)).1
  have hidx_act : ∀ v : {v // v ∈ t}, Thomson.dot y (p (idxOf v)) = s :=
    fun v => (Classical.choose_spec (ht_mem v.1 v.2)).2
  let t0 : Finset (Fin 11) := t.attach.image idxOf
  have ht0_sub : t0 ⊆ A := by
    intro j hj
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hj
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hidx_act v
  have ht0_card : t0.card ≤ 3 :=
    (Finset.card_image_le).trans (by rw [Finset.card_attach]; exact ht_card)
  have hrem : 3 - t0.card ≤ (A \ t0).card := by
    have hsd : t0.card + (A \ t0).card = A.card := by
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset ht0_sub]
    omega
  obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem
  let S : Finset (Fin 11) := t0 ∪ R
  have ht0S : t0 ⊆ S := Finset.subset_union_left
  have hSA : S ⊆ A := Finset.union_subset ht0_sub (hR_sub.trans Finset.sdiff_subset)
  have hScard : S.card = 3 := by
    have hdisj : Disjoint t0 R :=
      Disjoint.mono_right hR_sub disjoint_sdiff_self_right
    rw [Finset.card_union_of_disjoint hdisj, hR_card]
    omega
  -- Step 3: Unpack convex combination on t and push weights to S
  obtain ⟨I, _, w, z, hw0, hw1, hz, hzsum⟩ := mem_convexHull_iff_exists_fintype.mp hconv
  let jOf : I → Fin 11 := fun α => idxOf ⟨z α, hz α⟩
  have hjOf_mem : ∀ α : I, jOf α ∈ S := fun α =>
    ht0S (Finset.mem_image.mpr ⟨⟨z α, hz α⟩, Finset.mem_attach _ _, rfl⟩)
  have hjOf_pt : ∀ (α : I) (k : Fin 3), p (jOf α) k = (WithLp.ofLp (z α)) k := by
    intro α k
    have h1 := congrArg (fun x => (WithLp.ofLp x) k) (hidx_eq ⟨z α, hz α⟩)
    exact h1
  let W : Fin 11 → ℝ := fun j => ∑ α : I, if jOf α = j then w α else 0
  have hW0 : ∀ j : Fin 11, 0 ≤ W j := fun j =>
    Finset.sum_nonneg (fun α _ => by split_ifs <;> [exact hw0 α; exact le_refl 0])
  have hW1 : ∑ j ∈ S, W j = 1 := by
    dsimp only [W]
    rw [Finset.sum_comm]
    have hinner : ∀ α : I, (∑ j ∈ S, if jOf α = j then w α else 0) = w α := by
      intro α
      rw [Finset.sum_ite_eq S (jOf α) (fun _ => w α), if_pos (hjOf_mem α)]
    rw [Finset.sum_congr rfl (fun α _ => hinner α), hw1]
  have hWcomb : ∀ k : Fin 3, ∑ j ∈ S, W j * p j k = s * y k := by
    intro k
    dsimp only [W]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ α : I, (∑ j ∈ S, (if jOf α = j then w α else 0) * p j k) = w α * (WithLp.ofLp (z α)) k := by
      intro α
      have : ∀ j ∈ S, (if jOf α = j then w α else 0) * p j k =
          if jOf α = j then w α * p (jOf α) k else 0 := by
        intro j _; split_ifs with h <;> [rw [h]; ring]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq S (jOf α) (fun _ => w α * p (jOf α) k),
          if_pos (hjOf_mem α), hjOf_pt α k]
    rw [Finset.sum_congr rfl (fun α _ => hinner α)]
    have hz_k := congrArg (fun x => (WithLp.ofLp x) k) hzsum
    simpa using hz_k
  -- Step 4: Build σ : Equiv.Perm (Fin 11) mapping Fin 3 -> S and Fin 8 -> Sᶜ
  have hS_fcard : Fintype.card {x : Fin 11 // x ∈ S} = 3 := by
    rw [Fintype.card_coe, hScard]
  have hSc_card : Fintype.card {x : Fin 11 // x ∉ S} = 8 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hS_fcard]
  let eS : Fin 3 ≃ {x : Fin 11 // x ∈ S} := (Fintype.equivFinOfCardEq hS_fcard).symm
  let eSc : Fin 8 ≃ {x : Fin 11 // x ∉ S} := (Fintype.equivFinOfCardEq hSc_card).symm
  let split38 : Fin 3 ⊕ Fin 8 ≃ Fin (3 + 8) := finSumFinEquiv
  let σ : Equiv.Perm (Fin 11) :=
    split38.symm.trans ((Equiv.sumCongr eS eSc).trans (Equiv.Set.sumCompl (S : Set (Fin 11))))
  have hσ_b : ∀ a : Fin 3, σ (Fin.castAdd 8 a) = (eS a).1 := by
    intro a
    have hsp : split38.symm (Fin.castAdd 8 a) = Sum.inl a := by
      apply split38.injective
      simp [split38]
      rfl
    simp [σ, hsp]
    rfl
  refine ⟨y, σ, fun a => W (eS a).1, hy, fun i => hatt (σ i), ?_, fun a => hW0 _, ?_, ?_⟩
  · intro a
    rw [hσ_b a]
    exact (Finset.mem_filter.mp (hSA (eS a).2)).2
  · have : ∑ a : Fin 3, W (eS a).1 = ∑ x : {x // x ∈ S}, W x.1 :=
      Fintype.sum_equiv eS _ _ (fun _ => rfl)
    rw [this, Finset.univ_eq_attach, Finset.sum_attach S W, hW1]
  · intro k
    simp_rw [hσ_b]
    have : ∑ a : Fin 3, W (eS a).1 * p (eS a).1 k = ∑ x : {x // x ∈ S}, W x.1 * p x.1 k :=
      Fintype.sum_equiv eS _ _ (fun _ => rfl)
    rw [this, Finset.univ_eq_attach, Finset.sum_attach S (fun j => W j * p j k), hWcomb k]

/-- Energy split of an 11-site configuration into the `(3, 8)` populations `BB (3)`, `BO (24)`, `OO (28)`. -/
theorem energy_split3 (q : Thomson.Configuration 11) :
    let b : Fin 3 → V3 := fun a => q (Fin.castAdd 8 a)
    let o : Fin 8 → V3 := fun m => q (Fin.natAdd 3 m)
    (∑ i : Fin 11, ∑ j : Fin 11, if j ≠ i then 1 / chd (q i) (q j) else 0) / 2 =
      (∑ a : Fin 3, ∑ a' : Fin 3, if a' ≠ a then 1 / chd (b a) (b a') else 0) / 2 +
      (∑ a : Fin 3, ∑ m : Fin 8, 1 / chd (b a) (o m)) +
      (∑ m : Fin 8, ∑ m' : Fin 8, if m' ≠ m then 1 / chd (o m) (o m') else 0) / 2 := by
  intro b o
  have hgs : ∀ i j : Fin 11, 1 / chd (q i) (q j) = 1 / chd (q j) (q i) := fun i j => by
    simp only [chd, Thomson.StarInst7.dot3_comm (q i) (q j)]
  have sum11 : ∀ f : Fin 11 → ℝ, ∑ i : Fin 11, f i =
      (∑ a : Fin 3, f (Fin.castAdd 8 a)) + (∑ m : Fin 8, f (Fin.natAdd 3 m)) :=
    fun f => @Fin.sum_univ_add ℝ _ 3 8 f
  rw [sum11,
      Finset.sum_congr rfl (fun a _ => sum11 _),
      Finset.sum_congr rfl (fun m _ => sum11 _)]
  have h_cb0 : ∀ (a : Fin 3) (m : Fin 8), Fin.natAdd 3 m ≠ Fin.castAdd 8 a := by
    intro a m h
    have := congrArg Fin.val h
    simp at this; omega
  have h_cb : ∀ (a : Fin 3) (m : Fin 8),
      (if Fin.natAdd 3 m ≠ Fin.castAdd 8 a then 1 / chd (q (Fin.castAdd 8 a)) (q (Fin.natAdd 3 m)) else 0) =
        1 / chd (q (Fin.castAdd 8 a)) (q (Fin.natAdd 3 m)) :=
    fun a m => if_pos (h_cb0 a m)
  have h_bc : ∀ (m : Fin 8) (a : Fin 3),
      (if Fin.castAdd 8 a ≠ Fin.natAdd 3 m then 1 / chd (q (Fin.natAdd 3 m)) (q (Fin.castAdd 8 a)) else 0) =
        1 / chd (q (Fin.natAdd 3 m)) (q (Fin.castAdd 8 a)) :=
    fun m a => if_pos (fun h => h_cb0 a m h.symm)
  have h_cc : ∀ a a' : Fin 3, (Fin.castAdd 8 a' ≠ Fin.castAdd 8 a) ↔ (a' ≠ a) := by
    intro a a'
    constructor
    · intro h he; apply h; rw [he]
    · intro h he; apply h; exact Fin.ext (by simpa using congrArg Fin.val he)
  have h_nn : ∀ m m' : Fin 8, (Fin.natAdd 3 m' ≠ Fin.natAdd 3 m) ↔ (m' ≠ m) := by
    intro m m'
    constructor
    · intro h he; apply h; rw [he]
    · intro h he; apply h; exact Fin.ext (by have := congrArg Fin.val he; simp at this; omega)
  simp only [h_cb, h_bc, h_cc, h_nn, Finset.sum_add_distrib]
  have hswap : ∑ m : Fin 8, ∑ a : Fin 3, 1 / chd (q (Fin.natAdd 3 m)) (q (Fin.castAdd 8 a)) =
      ∑ a : Fin 3, ∑ m : Fin 8, 1 / chd (q (Fin.castAdd 8 a)) (q (Fin.natAdd 3 m)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro m _
    exact hgs _ _
  rw [hswap]
  dsimp only [b, o]
  ring

end Thomson.Cap3
