import Mathlib
import GaugeFrameEstimate

/-!
# The gauge estimate at radius 1/2000

The same estimate as `Thomson.gauge_defect`, for `n` within `1/2000` of the north
pole and `v` within `1/2000` of a point `(P_x, 0, P_z)` with `P_x ≥ 9/10`,
`|P_z| ≤ 1/5`: the diagonal defect of the gauge matrix is at most `(7/4000)²`.

Written by Claude (advisory).  No `sorry` or `axiom`.
-/

namespace Thomson

set_option maxHeartbeats 1000000 in
/-- Diagonal of the gauge matrix near the reference frame, radius `1/2000`. -/
theorem gauge_defect_wide (n v : Fin 3 → ℝ) (hn : (n 0) ^ 2 + (n 1) ^ 2 + (n 2) ^ 2 = 1)
    (hv : (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 = 1)
    (hn0 : |n 0| ≤ 1 / 2000) (hn1 : |n 1| ≤ 1 / 2000)
    (hn2 : 2 - 2 * n 2 ≤ (1 / 2000 : ℝ) ^ 2)
    (hv1 : |v 1| ≤ 1 / 2000) (hv0 : 9 / 10 - 1 / 2000 ≤ v 0)
    (hv2 : |v 2| ≤ 1 / 5 + 1 / 2000) :
    (gdot n v) ^ 2 < 1 ∧
      (2 - 2 * gaugeMat n v 0 0) + (2 - 2 * gaugeMat n v 1 1) + (2 - 2 * gaugeMat n v 2 2)
        ≤ (7 / 4000 : ℝ) ^ 2 := by
  have hv0a : |v 0| ≤ 1 :=
    abs_le_one_of_unit (r := (v 1) ^ 2 + (v 2) ^ 2) (by positivity) (by linear_combination hv)
  have hn2a : |n 2| ≤ 1 :=
    abs_le_one_of_unit (r := (n 0) ^ 2 + (n 1) ^ 2) (by positivity) (by linear_combination hn)
  have hn2l : (99 / 100 : ℝ) ≤ n 2 := by
    have e : (1 / 2000 : ℝ) ^ 2 = 1 / 4000000 := by norm_num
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
  have hyb : |v 1 - gdot n v * n 1| ≤ 121 / 100 * (1 / 2000) := by
    have a := absmul hcabs hn1
    have b := abs_sub (v 1) (gdot n v * n 1)
    linarith
  have hzid : v 2 - gdot n v * n 2
      = v 2 * ((n 0) ^ 2 + (n 1) ^ 2) - (n 0 * v 0 + n 1 * v 1) * n 2 := by
    have hC : gdot n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := rfl
    rw [hC]
    linear_combination (-(v 2)) * hn
  have hzb : |v 2 - gdot n v * n 2| ≤ 101 / 100 * (1 / 2000) := by
    rw [hzid]
    have s0 : |(n 0) ^ 2 + (n 1) ^ 2| ≤ 2 * (1 / 2000 : ℝ) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      have q0 := sq_le_of_abs hn0
      have q1 := sq_le_of_abs hn1
      linarith
    have a := absmul hv2 s0
    have b0 := absmul hn0 hv0a
    have b1 := absmul hn1 hv1
    have b2 : |n 0 * v 0 + n 1 * v 1| ≤ 1 / 2000 * 1 + 1 / 2000 * (1 / 2000) :=
      le_trans (abs_add_le _ _) (add_le_add b0 b1)
    have c := absmul b2 hn2a
    have d := abs_sub (v 2 * ((n 0) ^ 2 + (n 1) ^ 2)) ((n 0 * v 0 + n 1 * v 1) * n 2)
    have e1 : (1 / 5 + 1 / 2000 : ℝ) * (2 * (1 / 2000 : ℝ) ^ 2) ≤ 1 / 1000 * (1 / 2000) := by
      norm_num
    have e2 : ((1 / 2000 : ℝ) * 1 + 1 / 2000 * (1 / 2000)) * 1 ≤ 10005 / 10000 * (1 / 2000) := by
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
  have he1 : |gE n v 1| ≤ 125 / 100 * (1 / 2000) := by
    have a := absmul hTa hyb
    rw [ee1]
    have e : (103 / 100 : ℝ) * (121 / 100 * (1 / 2000)) ≤ 125 / 100 * (1 / 2000) := by norm_num
    linarith
  have he2 : |gE n v 2| ≤ 105 / 100 * (1 / 2000) := by
    have a := absmul hTa hzb
    rw [ee2]
    have e : (103 / 100 : ℝ) * (101 / 100 * (1 / 2000)) ≤ 105 / 100 * (1 / 2000) := by norm_num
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
  have f0b : |n 1 * gE n v 2 - n 2 * gE n v 1| ≤ 126 / 100 * (1 / 2000) := by
    have a := absmul hn1 he2
    have b := absmul hn2a he1
    have d := abs_sub (n 1 * gE n v 2) (n 2 * gE n v 1)
    have e : (1 / 2000 : ℝ) * (105 / 100 * (1 / 2000)) ≤ 1 / 100 * (1 / 2000) := by norm_num
    linarith
  have f2b : |n 0 * gE n v 1 - n 1 * gE n v 0| ≤ 101 / 100 * (1 / 2000) := by
    have a := absmul hn0 he1
    have b := absmul hn1 e0a
    have d := abs_sub (n 0 * gE n v 1) (n 1 * gE n v 0)
    have e : (1 / 2000 : ℝ) * (125 / 100 * (1 / 2000)) ≤ 1 / 100 * (1 / 2000) := by norm_num
    linarith
  have f1l : 0 ≤ n 2 * gE n v 0 - n 0 * gE n v 2 := by
    have a := absmul hn0 he2
    have b := mul_le_mul hn2l he0 (by norm_num) (by linarith)
    have c := (abs_le.mp a).2
    have e : (1 / 2000 : ℝ) * (105 / 100 * (1 / 2000)) ≤ 1 / 100 := by norm_num
    have e' : (0 : ℝ) < 99 / 100 * (89 / 100) - 1 / 100 := by norm_num
    linarith
  have D2 := defect_le (x := n 2 * gE n v 0 - n 0 * gE n v 2)
    (y := n 1 * gE n v 2 - n 2 * gE n v 1) (z := n 0 * gE n v 1 - n 1 * gE n v 0)
    (by linear_combination hf) f1l
  have f0s := sq_le_of_abs f0b
  have f2s := sq_le_of_abs f2b
  rw [e00, e11, e22]
  have n1 : (125 / 100 * (1 / 2000) : ℝ) ^ 2 = 390625 / 1000000000000 := by norm_num
  have n2 : (105 / 100 * (1 / 2000) : ℝ) ^ 2 = 275625 / 1000000000000 := by norm_num
  have n3 : (126 / 100 * (1 / 2000) : ℝ) ^ 2 = 396900 / 1000000000000 := by norm_num
  have n4 : (101 / 100 * (1 / 2000) : ℝ) ^ 2 = 255025 / 1000000000000 := by norm_num
  have n5 : (1 / 2000 : ℝ) ^ 2 = 250000 / 1000000000000 := by norm_num
  have n6 : (7 / 4000 : ℝ) ^ 2 = 3062500 / 1000000000000 := by norm_num
  rw [n1] at he1s
  rw [n2] at he2s
  rw [n3] at f0s
  rw [n4] at f2s
  rw [n5] at hn2
  rw [n6]
  linarith

end Thomson

#print axioms Thomson.gauge_defect_wide
