import Torque731
import Frame731Defs

/-! DERIVATION.md §4. Express the cap and the anisotropy lower bound in the
coordinates used by the arc calculation. The two substitutions work for any
vectors admitting the stated coordinate expansion, without division by g.
The LDL comparison for the reference rows is an explicit input. -/

namespace Thomson.R731
noncomputable section
open Finset

def arcDot (v y : Fin 3 → ℝ) : ℝ := ∑ k, v k * y k

def arcGapForm (t g c b a p q : ℝ) : ℝ :=
  let u := 1 - t / 2
  let s := t * (1 - t / 4)
  (u - (1 / 5) * s) * a + (1 + (1 / 5) * u) * (g * c * p + g * b * q) - 0.566898

def arcEtaForm (t g c b : ℝ) (w A P Q : Fin 3 → ℝ) : ℝ :=
  let u := 1 - t / 2
  ∑ z, w z * (A z * (u - 1) + P z * (g * c) + Q z * (g * b)) ^ 2

/-- Lower comparison of the shifted reference frame with three weighted squares. -/
def arcLDL (R : Fin 11 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ y : Fin 3 → ℝ, (∑ z, w z * (arcDot (V z) y)^2) ≤
    ∑ k, ∑ l, y k * y l * (frA R k l + (if k = l then 0.11217 else 0))

private theorem arc_linear (x r e f v : Fin 3 → ℝ) (t g c b : ℝ)
    (hx : ∀ k, x k = (1 - t / 2) * r k + g * (c * e k + b * f k)) :
    arcDot v x = arcDot v r * (1 - t / 2) + arcDot v e * (g * c) + arcDot v f * (g * b) := by
  simp only [arcDot, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hx k]
  ring

/-- Pair-cap gap in the local basis at site i. -/
theorem arcGap (X R : Fin 11 → Fin 3 → ℝ) (i j : Fin 11) (e f : Fin 3 → ℝ)
    (t g c b : ℝ)
    (hx : ∀ k, X i k = (1 - t / 2) * R i k + g * (c * e k + b * f k)) :
    tqGap X R i j t =
      arcGapForm t g c b (arcDot (R j) (R i)) (arcDot (R j) e) (arcDot (R j) f) := by
  have hc (v : Fin 3 → ℝ) : (∑ k, v k * R j k) = arcDot (R j) v :=
    sum_congr rfl fun k _ => mul_comm _ _
  unfold tqGap arcGapForm
  rw [hc (X i), hc (R i), arc_linear _ _ _ _ (R j) t g c b hx]
  ring

/-- The shifted frame at Xᵢ − Rᵢ dominates the arc expression. -/
theorem arcEta (X R : Fin 11 → Fin 3 → ℝ) (i : Fin 11) (e f : Fin 3 → ℝ)
    (t g c b : ℝ) (w : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ)
    (hx : ∀ k, X i k = (1 - t / 2) * R i k + g * (c * e k + b * f k))
    (hldl : arcLDL R w V) :
    arcEtaForm t g c b w (fun z => arcDot (V z) (R i)) (fun z => arcDot (V z) e)
      (fun z => arcDot (V z) f) ≤ frEta X R i := by
  refine le_trans (le_of_eq ?_) (hldl (fun k => X i k - R i k))
  unfold arcEtaForm
  dsimp only
  refine sum_congr rfl fun z _ => ?_
  have hd : arcDot (V z) (fun k => X i k - R i k) =
      arcDot (V z) (X i) - arcDot (V z) (R i) := by
    simp only [arcDot, mul_sub, sum_sub_distrib]
  rw [hd, arc_linear _ _ _ _ (V z) t g c b hx]
  ring

/-- A reference matrix identity is sufficient to discharge the square comparison. -/
theorem arcLDL_of_eq (R : Fin 11 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ)
    (heq : ∀ k l, frA R k l + (if k = l then 0.11217 else 0) =
      ∑ z, w z * V z k * V z l) : arcLDL R w V := by
  intro y
  apply le_of_eq
  simp only [heq, arcDot, sq, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun z _ => ?_
  ring

private theorem arc_frame_eq (R : Fin 11 → Fin 3 → ℝ) (y : Fin 3 → ℝ) :
    (∑ k, ∑ l, y k * y l * (frA R k l + (if k = l then 0.11217 else 0))) =
    (∑ j, (∑ k, R j k * y k)^2) - (11 / 3 - 0.11217) * (∑ k, y k ^ 2) := by
  have hdiag (a : ℝ) : (∑ k, ∑ l, y k * y l * (if k = l then a else 0)) =
      a * (∑ k, y k ^ 2) := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  have hsq : (∑ k, ∑ l, y k * y l * (∑ j, R j k * R j l)) =
      (∑ j, (∑ k, R j k * y k)^2) := by
    simp only [sq, sum_mul_sum]
    simp only [mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => ?_
    ring
  simp only [frA, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [hsq, hdiag, hdiag]
  ring

/-- The same comparison with nonnegative weights supplies the frame input of tqPhysical. -/
theorem arcLDL_frame (R : Fin 11 → Fin 3 → ℝ) (w : Fin 3 → ℝ) (V : Fin 3 → Fin 3 → ℝ)
    (hldl : arcLDL R w V) (hw : ∀ z, 0 ≤ w z) :
    ∀ y : Fin 3 → ℝ, (11 / 3 - 0.11217) * (∑ k, y k ^ 2) ≤
      ∑ j, (∑ k, R j k * y k) ^ 2 := by
  intro y
  have hl := hldl y
  rw [arc_frame_eq] at hl
  exact sub_nonneg.mp ((sum_nonneg fun z _ => mul_nonneg (hw z) (sq_nonneg _)).trans hl)

end
end Thomson.R731

#print axioms Thomson.R731.arcGap
#print axioms Thomson.R731.arcEta
#print axioms Thomson.R731.arcLDL_of_eq
#print axioms Thomson.R731.arcLDL_frame
