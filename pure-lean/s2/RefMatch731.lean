import Ref731
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Archive-coordinate check for DERIVATION.md. The lightweight data declarations
below reproduce the definitions in ArchiveRoot.lean (raw through corrected)
using local names. The norm estimates and all box comparisons are exact.
The orbit definition uses the same action and principal angles as ArchiveRoot.
Binding the local names in an importing module requires definitional equality
with the archive, not a numerical transfer estimate. -/

namespace Thomson.R731
noncomputable section
open Finset

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def refRaw (i : Fin 11) : Fin 3 → ℝ := match i.val with
  | 0 => ![(8952540078323727 / 18014398509481984 : ℝ), (-2589016574873015 / 4503599627370496 : ℝ), (5854965213495273 / 9007199254740992 : ℝ)]
  | 1 => ![(-6906454937568491 / 288230376151711744 : ℝ), (-2245493517151785 / 2251799813685248 : ℝ), (-2552486078446109 / 36028797018963968 : ℝ)]
  | 2 => ![(-4926932719771909 / 9007199254740992 : ℝ), (-1638966487987053 / 4503599627370496 : ℝ), (-3395221929214245 / 4503599627370496 : ℝ)]
  | 3 => ![(-7894060946250477 / 9007199254740992 : ℝ), (2025557985030687 / 4503599627370496 : ℝ), (-6199225227208169 / 36028797018963968 : ℝ)]
  | 4 => ![(1207284110743455 / 2251799813685248 : ℝ), (28479834130653 / 70368744177664 : ℝ), (3336165524610053 / 4503599627370496 : ℝ)]
  | 5 => ![(-1720761970228981 / 2251799813685248 : ℝ), (-4650348811331435 / 9007199254740992 : ℝ), (6964925330992091 / 18014398509481984 : ℝ)]
  | 6 => ![(-5368659836306303 / 2305843009213693952 : ℝ), (9001538931211745 / 9007199254740992 : ℝ), (2548668520268529 / 72057594037927936 : ℝ)]
  | 7 => ![(-8009785705449125 / 18014398509481984 : ℝ), (5107182004216471 / 18014398509481984 : ℝ), (7653080729141321 / 9007199254740992 : ℝ)]
  | 8 => ![(8390295804546879 / 9007199254740992 : ℝ), (5813607438063445 / 18014398509481984 : ℝ), (-6043928346144525 / 36028797018963968 : ℝ)]
  | 9 => ![(1378034821797683 / 2251799813685248 : ℝ), (-2148567084739953 / 4503599627370496 : ℝ), (-5681601607179385 / 9007199254740992 : ℝ)]
  | _ => ![(1357431905180333 / 18014398509481984 : ℝ), (8590812918380021 / 18014398509481984 : ℝ), (-7887868306497963 / 9007199254740992 : ℝ)]

def refNormSq (i : Fin 11) : ℝ := ∑ k : Fin 3, refRaw i k ^ 2
def refCorrected (i : Fin 11) (k : Fin 3) : ℝ := refRaw i k / Real.sqrt (refNormSq i)

private theorem refNorm_bounds (i : Fin 11) :
    (1 - 1/10^12)^2 ≤ refNormSq i ∧ refNormSq i ≤ (1 + 1/10^12)^2 := by
  fin_cases i <;>
    norm_num [refNormSq, refRaw, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]

private theorem refRaw_bounds (i : Fin 11) (k : Fin 3) :
    val (Rbox i k).lo + 1/10^12 ≤ refRaw i k ∧ refRaw i k ≤ val (Rbox i k).hi - 1/10^12 := by
  fin_cases i <;> fin_cases k <;>
    norm_num [val, scale, Rbox, refRaw, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]

private theorem refRaw_ends (i : Fin 11) (k : Fin 3) :
    |val (Rbox i k).lo| ≤ 1 ∧ |val (Rbox i k).hi| ≤ 1 := by
  have h : -scale ≤ (Rbox i k).lo ∧ (Rbox i k).lo ≤ scale ∧
      -scale ≤ (Rbox i k).hi ∧ (Rbox i k).hi ≤ scale := by
    fin_cases i <;> fin_cases k <;> decide +kernel
  have h1 : val scale = 1 := by norm_num [val, scale]
  have h2 : val (-scale) = -1 := by rw [val_neg, h1]
  exact ⟨abs_le.mpr ⟨h2.ge.trans (val_mono h.1), (val_mono h.2.1).trans h1.le⟩,
    abs_le.mpr ⟨h2.ge.trans (val_mono h.2.2.1), (val_mono h.2.2.2).trans h1.le⟩⟩

private theorem refNorm_pos (i : Fin 11) : 0 < refNormSq i :=
  lt_of_lt_of_le (by norm_num) (refNorm_bounds i).1

theorem refCorrected_unit (i : Fin 11) : ∑ k, refCorrected i k ^ 2 = 1 := by
  simp only [refCorrected, div_pow]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Real.sq_sqrt (refNorm_pos i).le, ← div_eq_mul_inv]
  exact div_self (refNorm_pos i).ne'

private theorem refNorm_shift (i : Fin 11) {x : ℝ} (hx : |x| ≤ 1) :
    -(1/10^12) ≤ x * Real.sqrt (refNormSq i) - x ∧
    x * Real.sqrt (refNormSq i) - x ≤ 1/10^12 := by
  obtain ⟨hl,hu⟩ := refNorm_bounds i
  have hn : |Real.sqrt (refNormSq i) - 1| ≤ 1/10^12 := by
    apply abs_le.mpr
    constructor
    · linarith only [Real.le_sqrt_of_sq_le hl]
    · linarith only [(Real.sqrt_le_iff.mpr ⟨by norm_num, hu⟩)]
  have h := mul_le_mul hx hn (abs_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)
  rw [← abs_mul, mul_sub, mul_one, one_mul] at h
  exact abs_le.mp h

/-- Each of the eleven independently normalized rows is enclosed coordinatewise. -/
theorem refCorrected_mem (i : Fin 11) (k : Fin 3) :
    (Rbox i k).Holds (refCorrected i k) := by
  have hp := Real.sqrt_pos.mpr (refNorm_pos i)
  obtain ⟨hl,hu⟩ := refRaw_bounds i k
  obtain ⟨ha,hb⟩ := refRaw_ends i k
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [hl, (refNorm_shift i ha).2]),
    (div_le_iff₀ hp).mpr (by linarith only [hu, (refNorm_shift i hb).1])⟩

def refAngleAt (p : Fin 11 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 11))
    (B : Fin 3 → Fin 3 → ℝ) : ℝ :=
  ∑ i, (Real.arccos (∑ k, (∑ l, B k l * p (σ i) l) * refCorrected i k))^2

def refOrbitSquares (p : Fin 11 → Fin 3 → ℝ) : Set ℝ :=
  ⋃ σ : Equiv.Perm (Fin 11), refAngleAt p σ ''
    {B | ∀ l m, (∑ k, B k l * B k m) = if l = m then 1 else 0}

/-- No attainment hypothesis is needed for this direction of the quotient bound. -/
theorem refFar (p : Fin 11 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 11))
    (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ l m, (∑ k, B k l * B k m) = if l = m then 1 else 0)
    (h : ¬ sInf (refOrbitSquares p) ≤ (1170599/1600000 : ℝ)^2) :
    (1170599/1600000 : ℝ)^2 < refAngleAt p σ B := by
  have hb : BddBelow (refOrbitSquares p) := by
    refine ⟨0, fun a ha => ?_⟩
    obtain ⟨ρ, C, _, rfl⟩ := Set.mem_iUnion.mp ha
    exact sum_nonneg fun _ _ => sq_nonneg _
  exact (not_le.mp h).trans_le (csInf_le hb (Set.mem_iUnion.mpr ⟨σ,B,hB,rfl⟩))

/-- Squared principal angles expressed directly in terms of the posed chords. -/
theorem refFar_chord (p : Fin 11 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 11))
    (B : Fin 3 → Fin 3 → ℝ)
    (hB : ∀ l m, (∑ k, B k l * B k m) = if l = m then 1 else 0)
    (h : ¬ sInf (refOrbitSquares p) ≤ (1170599/1600000 : ℝ)^2)
    (hu : ∀ i, (∑ k, (∑ l, B k l * p (σ i) l)^2) = 1) :
    ((1170599/1600000 : ℝ) - 7/10^15)^2 ≤
      ∑ i, (Real.arccos (1 - (∑ k, ((∑ l, B k l * p (σ i) l) - refCorrected i k)^2)/2))^2 := by
  refine le_trans (show ((1170599/1600000 : ℝ)-7/10^15)^2 ≤
    (1170599/1600000 : ℝ)^2 by norm_num) ((refFar p σ B hB h).le.trans_eq ?_)
  refine sum_congr rfl fun i _ => ?_
  have hd (x y : Fin 3 → ℝ) (hx : ∑ k, x k^2 = 1) (hy : ∑ k, y k^2 = 1) :
      (∑ k, x k * y k) = 1 - (∑ k, (x k - y k)^2) / 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum, hx, hy]
    ring
  rw [hd _ _ (hu i) (refCorrected_unit i)]

end
end Thomson.R731

#print axioms Thomson.R731.refCorrected_mem
#print axioms Thomson.R731.refCorrected_unit
#print axioms Thomson.R731.refFar
#print axioms Thomson.R731.refFar_chord
