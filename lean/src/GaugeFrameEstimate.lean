import Mathlib
import GaugeFrame

/-!
# The gauge matrix of two unit vectors, and its distance from the identity

`gaugeMat n v` has rows `e₁, n × e₁, n` with `e₁ = (v - (n·v) n)/√(1-(n·v)²)`.
It is orthogonal, sends `n` to the north pole and `v` to a point with `y = 0`
and `x > 0`.  `gauge_defect` bounds its diagonal when `n` and `v` are within
`1/10000` of the north pole and of a point `(P_x, 0, P_z)`, `P_x ≥ 9/10`,
`|P_z| ≤ 1/5`.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace Thomson

/-- `n · v`. -/
def gdot (n v : Fin 3 → ℝ) : ℝ := n 0 * v 0 + n 1 * v 1 + n 2 * v 2

/-- The normalizing factor `1 / √(1 - (n·v)²)`. -/
noncomputable def gT (n v : Fin 3 → ℝ) : ℝ := (Real.sqrt (1 - (gdot n v) ^ 2))⁻¹

/-- The normalized part of `v` orthogonal to `n`. -/
noncomputable def gE (n v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun k => gT n v * (v k - gdot n v * n k)

/-- The gauge matrix. -/
noncomputable def gaugeMat (n v : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ := frameMat (gE n v) n

theorem gT_pos (n v : Fin 3 → ℝ) (hc : (gdot n v) ^ 2 < 1) : 0 < gT n v :=
  inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))

theorem gT_sq (n v : Fin 3 → ℝ) (hc : (gdot n v) ^ 2 < 1) :
    (gT n v) ^ 2 * (1 - (gdot n v) ^ 2) = 1 := by
  have hpos : 0 < 1 - (gdot n v) ^ 2 := by linarith
  unfold gT
  rw [inv_pow, Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

theorem gE_unit (n v : Fin 3 → ℝ) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1)
    (hv : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1) (hc : (gdot n v) ^ 2 < 1) :
    (gE n v 0) ^ 2 + (gE n v 1) ^ 2 + (gE n v 2) ^ 2 = 1 := by
  have ht := gT_sq n v hc
  have hC : gdot n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := rfl
  simp only [gE]
  linear_combination (gT n v) ^ 2 * hv + (gT n v) ^ 2 * (gdot n v) ^ 2 * hn
    + (gT n v) ^ 2 * (2 * gdot n v) * hC + ht

theorem gE_orth (n v : Fin 3 → ℝ) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1) :
    gE n v 0 * n 0 + gE n v 1 * n 1 + gE n v 2 * n 2 = 0 := by
  have hC : gdot n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := rfl
  simp only [gE]
  linear_combination (-(gT n v)) * hC - (gT n v) * (gdot n v) * hn

theorem gaugeMat_cols (n v : Fin 3 → ℝ) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1)
    (hv : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1) (hc : (gdot n v) ^ 2 < 1) :
    ColumnsOrthonormal (gaugeMat n v) :=
  frameMat_cols _ _ (gE_unit n v hn hv hc) hn (gE_orth n v hn)

theorem gaugeMat_row_unit (n v : Fin 3 → ℝ) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1)
    (hv : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1) (hc : (gdot n v) ^ 2 < 1) :
    ∀ k : Fin 3, (gaugeMat n v k 0) ^ 2 + (gaugeMat n v k 1) ^ 2 + (gaugeMat n v k 2) ^ 2 = 1 :=
  frameMat_row_unit _ _ (gE_unit n v hn hv hc) hn (gE_orth n v hn)

theorem lin_frameMat (e n w : Fin 3 → ℝ) :
    lin (frameMat e n) w
      = ![e 0 * w 0 + e 1 * w 1 + e 2 * w 2,
          (n 1 * e 2 - n 2 * e 1) * w 0 + (n 2 * e 0 - n 0 * e 2) * w 1
            + (n 0 * e 1 - n 1 * e 0) * w 2,
          n 0 * w 0 + n 1 * w 1 + n 2 * w 2] := by
  funext k
  fin_cases k <;> simp [lin, frameMat, Fin.sum_univ_three]

/-- The gauge matrix sends `n` to the north pole. -/
theorem gauge_north (n v : Fin 3 → ℝ) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1) :
    lin (gaugeMat n v) n = ![0, 0, 1] := by
  have h0 := gE_orth n v hn
  have h1 : (n 1 * gE n v 2 - n 2 * gE n v 1) * n 0 + (n 2 * gE n v 0 - n 0 * gE n v 2) * n 1
      + (n 0 * gE n v 1 - n 1 * gE n v 0) * n 2 = 0 := by ring
  have h2 : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by linear_combination hn
  rw [gaugeMat, lin_frameMat, h0, h1, h2]

/-- The gauge matrix sends `v` into the half-plane `y = 0`, `x > 0`. -/
theorem gauge_meridian (n v : Fin 3 → ℝ) (hv : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1)
    (hc : (gdot n v) ^ 2 < 1) :
    lin (gaugeMat n v) v 1 = 0 ∧ 0 < lin (gaugeMat n v) v 0 := by
  have hC : gdot n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := rfl
  have ht := gT_sq n v hc
  have hT := gT_pos n v hc
  have h0 : gE n v 0 * v 0 + gE n v 1 * v 1 + gE n v 2 * v 2
      = gT n v * (1 - (gdot n v) ^ 2) := by
    simp only [gE]
    linear_combination (gT n v) * hv + (gT n v) * (gdot n v) * hC
  have h1 : (n 1 * gE n v 2 - n 2 * gE n v 1) * v 0 + (n 2 * gE n v 0 - n 0 * gE n v 2) * v 1
      + (n 0 * gE n v 1 - n 1 * gE n v 0) * v 2 = 0 := by
    simp only [gE]
    ring
  rw [gaugeMat, lin_frameMat]
  constructor
  · show (n 1 * gE n v 2 - n 2 * gE n v 1) * v 0 + (n 2 * gE n v 0 - n 0 * gE n v 2) * v 1
      + (n 0 * gE n v 1 - n 1 * gE n v 0) * v 2 = 0
    exact h1
  · show 0 < gE n v 0 * v 0 + gE n v 1 * v 1 + gE n v 2 * v 2
    rw [h0]
    exact mul_pos hT (by linarith)

theorem absmul {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

theorem abs_le_one_of_unit {x r : ℝ} (hr : 0 ≤ r) (h : x ^ 2 + r = 1) : |x| ≤ 1 := by
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (x + 1)]
  · nlinarith [sq_nonneg (x - 1)]

theorem sq_le_of_abs {x b : ℝ} (h : |x| ≤ b) : x ^ 2 ≤ b ^ 2 :=
  sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

theorem defect_le {x y z : ℝ} (hu : x ^ 2 + y ^ 2 + z ^ 2 = 1) (h0 : 0 ≤ x) :
    2 - 2 * x ≤ 2 * (y ^ 2 + z ^ 2) := by
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg (x - 1), sq_nonneg y, sq_nonneg z]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hx1), sq_nonneg y, sq_nonneg z]

theorem T_bounds {T c2 : ℝ} (ht : T ^ 2 * (1 - c2) = 1) (hT0 : 0 < T) (h0 : 0 ≤ c2)
    (h1 : c2 ≤ 441 / 10000) : 1 ≤ T ∧ T ≤ 103 / 100 := by
  have hT2a : 1 ≤ T ^ 2 := by nlinarith [mul_nonneg (sq_nonneg T) h0]
  have hT2b : T ^ 2 ≤ 10000 / 9559 := by
    nlinarith [mul_nonneg (sq_nonneg T) (sub_nonneg.mpr h1)]
  constructor
  · nlinarith
  · nlinarith

set_option maxHeartbeats 1000000 in
/-- Diagonal of the gauge matrix near the reference frame. -/
theorem gauge_defect (n v : Fin 3 → ℝ) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1)
    (hv : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1)
    (hn0 : |n 0| ≤ 1 / 10000) (hn1 : |n 1| ≤ 1 / 10000)
    (hn2 : 2 - 2 * n 2 ≤ (1 / 10000 : ℝ) ^ 2)
    (hv1 : |v 1| ≤ 1 / 10000) (hv0 : 9 / 10 - 1 / 10000 ≤ v 0)
    (hv2 : |v 2| ≤ 1 / 5 + 1 / 10000) :
    (gdot n v) ^ 2 < 1 ∧
      (2 - 2 * gaugeMat n v 0 0) + (2 - 2 * gaugeMat n v 1 1) + (2 - 2 * gaugeMat n v 2 2)
        ≤ (7 / 20000 : ℝ) ^ 2 := by
  have hv0a : |v 0| ≤ 1 :=
    abs_le_one_of_unit (r := (v 1) ^ 2 + (v 2) ^ 2) (by positivity) (by linear_combination hv)
  have hn2a : |n 2| ≤ 1 :=
    abs_le_one_of_unit (r := (n 0) ^ 2 + (n 1) ^ 2) (by positivity) (by linear_combination hn)
  have hn2l : (99 / 100 : ℝ) ≤ n 2 := by
    have e : (1 / 10000 : ℝ) ^ 2 = 1 / 100000000 := by norm_num
    rw [e] at hn2
    linarith
  -- the dot product
  have hcabs : |gdot n v| ≤ 21 / 100 := by
    have h : |n 0 * v 0 + n 1 * v 1 + n 2 * v 2|
        ≤ |n 0 * v 0| + |n 1 * v 1| + |n 2 * v 2| := abs_add_three _ _ _
    have a0 := absmul hn0 hv0a
    have a1 := absmul hn1 hv1
    have a2 := absmul hn2a hv2
    show |n 0 * v 0 + n 1 * v 1 + n 2 * v 2| ≤ 21 / 100
    linarith
  have hc2 : (gdot n v) ^ 2 ≤ 441 / 10000 := by
    have h := sq_le_of_abs hcabs
    have e : (21 / 100 : ℝ) ^ 2 = 441 / 10000 := by norm_num
    rw [e] at h
    exact h
  have hc : (gdot n v) ^ 2 < 1 := by linarith
  refine ⟨hc, ?_⟩
  have hT0 := gT_pos n v hc
  obtain ⟨hT1, hT2⟩ := T_bounds (gT_sq n v hc) hT0 (sq_nonneg _) hc2
  have hTa : |gT n v| ≤ 103 / 100 := by
    rw [abs_of_pos hT0]
    exact hT2
  -- the three components of h = v - c n
  have hyb : |v 1 - gdot n v * n 1| ≤ 121 / 100 * (1 / 10000) := by
    have a := absmul hcabs hn1
    have b := abs_sub (v 1) (gdot n v * n 1)
    linarith
  have hzid : v 2 - gdot n v * n 2
      = v 2 * ((n 0) ^ 2 + (n 1) ^ 2) - (n 0 * v 0 + n 1 * v 1) * n 2 := by
    have hC : gdot n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := rfl
    rw [hC]
    linear_combination (-(v 2)) * hn
  have hzb : |v 2 - gdot n v * n 2| ≤ 101 / 100 * (1 / 10000) := by
    rw [hzid]
    have s0 : |(n 0) ^ 2 + (n 1) ^ 2| ≤ 2 * (1 / 10000 : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have q0 := sq_le_of_abs hn0
      have q1 := sq_le_of_abs hn1
      linarith
    have a := absmul hv2 s0
    have b0 := absmul hn0 hv0a
    have b1 := absmul hn1 hv1
    have b2 : |n 0 * v 0 + n 1 * v 1| ≤ 1 / 10000 * 1 + 1 / 10000 * (1 / 10000) :=
      le_trans (abs_add_le _ _) (add_le_add b0 b1)
    have c := absmul b2 hn2a
    have d := abs_sub (v 2 * ((n 0) ^ 2 + (n 1) ^ 2)) ((n 0 * v 0 + n 1 * v 1) * n 2)
    have e1 : (1 / 5 + 1 / 10000 : ℝ) * (2 * (1 / 10000 : ℝ) ^ 2) ≤ 1 / 1000 * (1 / 10000) := by
      norm_num
    have e2 : ((1 / 10000 : ℝ) * 1 + 1 / 10000 * (1 / 10000)) * 1 ≤ 10001 / 10000 * (1 / 10000) := by
      norm_num
    linarith
  have hxb : 89 / 100 ≤ v 0 - gdot n v * n 0 := by
    have a := absmul hcabs hn0
    have := (abs_le.mp a).2
    linarith
  -- e = T h
  have ee0 : gE n v 0 = gT n v * (v 0 - gdot n v * n 0) := rfl
  have ee1 : gE n v 1 = gT n v * (v 1 - gdot n v * n 1) := rfl
  have ee2 : gE n v 2 = gT n v * (v 2 - gdot n v * n 2) := rfl
  have he1 : |gE n v 1| ≤ 125 / 100 * (1 / 10000) := by
    have a := absmul hTa hyb
    rw [ee1]
    have e : (103 / 100 : ℝ) * (121 / 100 * (1 / 10000)) ≤ 125 / 100 * (1 / 10000) := by norm_num
    linarith
  have he2 : |gE n v 2| ≤ 105 / 100 * (1 / 10000) := by
    have a := absmul hTa hzb
    rw [ee2]
    have e : (103 / 100 : ℝ) * (101 / 100 * (1 / 10000)) ≤ 105 / 100 * (1 / 10000) := by norm_num
    linarith
  have he0 : 89 / 100 ≤ gE n v 0 := by
    rw [ee0]
    have := mul_le_mul_of_nonneg_right hT1
      (show (0 : ℝ) ≤ v 0 - gdot n v * n 0 by linarith)
    linarith
  have heu := gE_unit n v hn hv hc
  have D1 := defect_le heu (by linarith : (0 : ℝ) ≤ gE n v 0)
  have he1s := sq_le_of_abs he1
  have he2s := sq_le_of_abs he2
  have e0a : |gE n v 0| ≤ 1 :=
    abs_le_one_of_unit (r := (gE n v 1) ^ 2 + (gE n v 2) ^ 2) (by positivity)
      (by linear_combination heu)
  -- second row f = n × e
  have e00 : gaugeMat n v 0 0 = gE n v 0 := by simp [gaugeMat, frameMat]
  have e11 : gaugeMat n v 1 1 = n 2 * gE n v 0 - n 0 * gE n v 2 := by
    simp [gaugeMat, frameMat]
  have e22 : gaugeMat n v 2 2 = n 2 := by simp [gaugeMat, frameMat]
  have e10 : gaugeMat n v 1 0 = n 1 * gE n v 2 - n 2 * gE n v 1 := by
    simp [gaugeMat, frameMat]
  have e12 : gaugeMat n v 1 2 = n 0 * gE n v 1 - n 1 * gE n v 0 := by
    simp [gaugeMat, frameMat]
  have hf := gaugeMat_row_unit n v hn hv hc 1
  rw [e10, e11, e12] at hf
  have f0b : |n 1 * gE n v 2 - n 2 * gE n v 1| ≤ 126 / 100 * (1 / 10000) := by
    have a := absmul hn1 he2
    have b := absmul hn2a he1
    have d := abs_sub (n 1 * gE n v 2) (n 2 * gE n v 1)
    have e : (1 / 10000 : ℝ) * (105 / 100 * (1 / 10000)) ≤ 1 / 100 * (1 / 10000) := by norm_num
    linarith
  have f2b : |n 0 * gE n v 1 - n 1 * gE n v 0| ≤ 101 / 100 * (1 / 10000) := by
    have a := absmul hn0 he1
    have b := absmul hn1 e0a
    have d := abs_sub (n 0 * gE n v 1) (n 1 * gE n v 0)
    have e : (1 / 10000 : ℝ) * (125 / 100 * (1 / 10000)) ≤ 1 / 100 * (1 / 10000) := by norm_num
    linarith
  have f1l : 0 ≤ n 2 * gE n v 0 - n 0 * gE n v 2 := by
    have a := absmul hn0 he2
    have b := mul_le_mul hn2l he0 (by norm_num) (by linarith)
    have c := (abs_le.mp a).2
    have e : (1 / 10000 : ℝ) * (105 / 100 * (1 / 10000)) ≤ 1 / 100 := by norm_num
    have e' : (0 : ℝ) < 99 / 100 * (89 / 100) - 1 / 100 := by norm_num
    linarith
  have D2 := defect_le (x := n 2 * gE n v 0 - n 0 * gE n v 2)
    (y := n 1 * gE n v 2 - n 2 * gE n v 1) (z := n 0 * gE n v 1 - n 1 * gE n v 0)
    (by linear_combination hf) f1l
  have f0s := sq_le_of_abs f0b
  have f2s := sq_le_of_abs f2b
  rw [e00, e11, e22]
  have n1 : (125 / 100 * (1 / 10000) : ℝ) ^ 2 = 15625 / 1000000000000 := by norm_num
  have n2 : (105 / 100 * (1 / 10000) : ℝ) ^ 2 = 11025 / 1000000000000 := by norm_num
  have n3 : (126 / 100 * (1 / 10000) : ℝ) ^ 2 = 15876 / 1000000000000 := by norm_num
  have n4 : (101 / 100 * (1 / 10000) : ℝ) ^ 2 = 10201 / 1000000000000 := by norm_num
  have n5 : (1 / 10000 : ℝ) ^ 2 = 10000 / 1000000000000 := by norm_num
  have n6 : (7 / 20000 : ℝ) ^ 2 = 122500 / 1000000000000 := by norm_num
  rw [n1] at he1s
  rw [n2] at he2s
  rw [n3] at f0s
  rw [n4] at f2s
  rw [n5] at hn2
  rw [n6]
  linarith

end Thomson

#print axioms Thomson.gaugeMat_cols
#print axioms Thomson.gauge_north
#print axioms Thomson.gauge_meridian
#print axioms Thomson.gauge_defect
