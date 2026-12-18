import Weights731
import MatchTables731
import RefMatch731
open Finset
namespace Thomson.R731
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
/-- Normalized original dual row, already permuted into archive order.
The diagonal is harmless on unit configurations. -/
noncomputable def rowValue (w : RawRow) (X : Fin 11 → Fin 3 → ℝ) : ℝ :=
  1 + (∑ i, ∑ j, ((w.coeff i j:ℝ)/2^60)*(2-2*arcDot (X i) (X j)))/2
noncomputable def rowScale (w : RawRow) : ℝ := (w.sn : ℝ)/2^47
def minCoeff (w : RawRow) (i j : Fin 11) :=
  let r := innerI (Rbox i) (Rbox j)
  min r.lo (2*w.sn*w.coeff i j*scale/2^107)
def rowFloor (w : RawRow) (i j : Fin 11) :=
  2*minCoeff w i j - (innerI (Rbox i) (Rbox j)).hi
def rowTotal (w : RawRow) := sumI fun i => sumI (rowFloor w i)
def priced (w : RawRow) : Bool := decide (
  0 < w.sn ∧ 2*(10000000-106)*w.sn*scale + 10000000*(2^47)*(rowTotal w - 11*scale)
      ≥ 276309000*(2^47)*scale)

theorem priced724 : priced raw724 = true := by decide +kernel
theorem priced726 : priced raw726 = true := by decide +kernel

private theorem check_price {w : RawRow} (h : priced w = true) :
    0 < rowScale w ∧ 13.81545 + rowScale w * 0.0000106 ≤
      rowScale w + (val (rowTotal w) - 11)/2 := by
  unfold priced at h
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true h
  constructor
  · unfold rowScale
    exact div_pos (by exact_mod_cast h₁) (by norm_num)
  have e := (Int.cast_le (R := ℝ)).mpr h₂
  norm_num [scale, val, rowScale] at e ⊢
  linarith only [e]

private theorem minCoeff_le (w : RawRow) (i j : Fin 11) :
    val (minCoeff w i j) ≤ 2 * rowScale w * ((w.coeff i j:ℝ)/2^60) := by
  refine le_trans (val_mono (min_le_right _ _)) ?_
  have h := Int.ediv_mul_le (2*w.sn*w.coeff i j*scale) (show (2:ℤ)^107 ≠ 0 by norm_num)
  have e := (Int.cast_le (R := ℝ)).mpr h
  norm_num [rowScale,val,scale] at e ⊢
  linarith only [e]

private theorem price_pair (w : RawRow) (i j : Fin 11) (x : ℝ) (hx : -1 ≤ x) (hx' : x ≤ 1) :
    val (rowFloor w i j) ≤ arcDot (refCorrected i) (refCorrected j)*x +
      rowScale w * ((w.coeff i j:ℝ)/2^60)*(2-2*x) := by
  have h : (innerI (Rbox i) (Rbox j)).Holds (arcDot (refCorrected i) (refCorrected j)) :=
    innerI_sound ⟨le_rfl,le_rfl⟩ (refCorrected_mem i) (refCorrected_mem j)
  have h1 : val (minCoeff w i j) ≤ arcDot (refCorrected i) (refCorrected j) :=
    (val_mono (min_le_left _ _)).trans h.1
  unfold rowFloor
  rw [sub_eq_add_neg, val_add, val_neg, two_mul, val_add]
  linarith only [h.2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr (minCoeff_le w i j)) (sub_nonneg.mpr hx')]

theorem paid_row (w : RawRow) (ok : priced w = true) (X : Fin 11 → Fin 3 → ℝ)
    (hu : ∀ i, ∑ k, X i k ^ 2 = 1) (hip : frIP X refCorrected ≤ 13.81545) :
    0.0000106 ≤ rowValue w X := by
  obtain ⟨hs,hp⟩ := check_price ok
  have h (i j : Fin 11) : -1 ≤ arcDot (X i) (X j) ∧ arcDot (X i) (X j) ≤ 1 := by
    have h1 : 0 ≤ ∑ k, (X i k + X j k)^2 := sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ ∑ k, (X i k - X j k)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [add_sq,sub_sq,sum_add_distrib,sum_sub_distrib,mul_assoc,← mul_sum,hu] at h1 h2
    unfold arcDot
    constructor <;> linarith only [h1,h2]
  have b : val (rowTotal w) ≤ (∑ i, ∑ j,
        (arcDot (X i) (X j) * arcDot (refCorrected i) (refCorrected j) +
          rowScale w * (((w.coeff i j:ℝ)/2^60)*(2-2*arcDot (X i) (X j))))) := by
    simp only [rowTotal,sumI_val]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rw [mul_comm (arcDot (X i) (X j)),← mul_assoc (rowScale w)]
    exact price_pair w i j _ (h i j).1 (h i j).2
  simp only [sum_add_distrib,← mul_sum] at b
  apply le_of_mul_le_mul_left _ hs
  rw [rowValue,mul_add,mul_one,← mul_div_assoc]
  unfold frIP at hip
  unfold arcDot at b ⊢
  linarith only [b,hip,hp]
end Thomson.R731
#print axioms Thomson.R731.paid_row
#print axioms Thomson.R731.priced724
#print axioms Thomson.R731.priced726
