import Frame731Defs

/-! Frame estimates for the 11-site common linear row. The input arrays
are already in a common pose. No rank hypothesis is used. -/
namespace Thomson.R731
noncomputable section
open Finset

private abbrev frMat := Fin 3 → Fin 3 → ℝ
private def frDot (A B : frMat) : ℝ := ∑ k, ∑ l, A k l * B k l
private def frTr (A : frMat) : ℝ := ∑ k, A k k
private def frDiag (t : ℝ) : frMat := fun k l => if k = l then t else 0

private theorem fr_dot_diag (A : frMat) (t : ℝ) :
    frDot A (frDiag t) = frTr A * t := by
  simp [frDot, frDiag, frTr, sum_mul, mul_ite]

private theorem fr_sq_add (A B : frMat) :
    frSq (A+B) = frSq A + frSq B + 2 * frDot A B := by
  simp only [frSq, frDot, Pi.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

private theorem fr_sq_sub (A B : frMat) :
    frSq (A-B) = frSq A + frSq B - 2 * frDot B A := by
  simp only [frSq, frDot, Pi.sub_apply, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

private theorem fr_sq_shift (A : frMat) (t : ℝ) :
    frSq (A + frDiag t) = frSq A + 3*t^2 + 2 * (frTr A * t) := by
  rw [fr_sq_add, fr_dot_diag]
  have h : frSq (frDiag t) = 3*t^2 := by
    simp [frSq, frDiag, ite_pow]
  rw [h]

private theorem fr_sq_young (A B : frMat) :
    frSq (A+B) ≤ (1+0.58/0.28273) * frSq A + (1+0.28273/0.58) * frSq B := by
  simp only [frSq, Pi.add_apply, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  nlinarith only [sq_nonneg (58000 * A k l - 28273 * B k l)]

variable (X R : Fin 11 → Fin 3 → ℝ)
private def frC : frMat := fun k l => ∑ i, X i k * R i l
private def frP : frMat := fun k l => ∑ i, (X i k - R i k) * (X i l - R i l)

private theorem fr_tr_zero (hX : ∀ i, ∑ k, (X i k)^2 = 1) :
    frTr (frA X) = 0 := by
  simp only [frTr, frA, if_true, sum_sub_distrib, ← sq]
  rw [sum_comm]
  norm_num [hX]

private theorem fr_tr_P : frTr (frP X R) = frD X R := by
  simp only [frTr, frP, frD, ← sq]
  exact sum_comm

private theorem fr_sq_P : frSq (frP X R) ≤ (frD X R)^2 := by
  have h : frD X R = ∑ k, ∑ i, (X i k - R i k)^2 := sum_comm
  rw [h, sq, sum_mul_sum]
  exact sum_le_sum fun k _ => sum_le_sum fun l _ =>
    sum_mul_sq_le_sq_mul_sq univ (fun i => X i k - R i k) (fun i => X i l - R i l)

private theorem fr_dot_P (M : frMat) :
    frDot (frP X R) M =
      ∑ i, ∑ k, ∑ l, (X i k - R i k) * (X i l - R i l) * M k l := by
  simp only [frDot, frP, sum_mul]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem fr_ip_sq : frIP X R = (frSq (frC X R) - 11)/2 := by
  unfold frIP frSq frC
  simp only [sq, sum_mul_sum]
  congr 2
  calc
    _ = ∑ i, ∑ k, ∑ l, ∑ j, X i k * X j k * (R i l * R j l) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      ring

private theorem fr_align
    (hs : ∀ k l, (∑ i, X i k * R i l) = ∑ i, X i l * R i k) :
    frA X + frA R - frP X R + frDiag (22/3) = frC X R + frC X R := by
  funext k l
  have h : (∑ i, X i k * X i l) + (∑ i, R i k * R i l) - frP X R k l =
      (∑ i, X i k * R i l) + (∑ i, X i l * R i k) := by
    simp only [frP, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [← hs k l] at h
  simp only [Pi.add_apply, Pi.sub_apply, frA, frC, frDiag]
  split <;> linarith only [h]

private theorem fr_dot_add (P A B : frMat) :
    frDot P (A+B) = frDot P A + frDot P B := by
  simp only [frDot, Pi.add_apply, mul_add, sum_add_distrib]

private theorem fr_dot_sub_self (P A : frMat) :
    frDot P (A-P) = frDot P A - frSq P := by
  simp only [frDot, Pi.sub_apply, mul_sub, sum_sub_distrib, frSq, sq]

private theorem fr_trace_difference (A : frMat) (ha : frTr A = 0) :
    frTr (A - frP X R) = -frD X R := by
  have ht : frTr (A - frP X R) = frTr A - frTr (frP X R) := by
    simp only [frTr, Pi.sub_apply, sum_sub_distrib]
  rw [ht, ha, fr_tr_P, zero_sub]

private theorem fr_trace_sum
    (hX : ∀ i, ∑ k, (X i k)^2 = 1) (hR : ∀ i, ∑ k, (R i k)^2 = 1) :
    frTr (frA X + frA R) = 0 := by
    change (∑ k, (frA X k k + frA R k k)) = 0
    rw [sum_add_distrib]
    change frTr (frA X) + frTr (frA R) = 0
    rw [fr_tr_zero X hX, fr_tr_zero R hR, add_zero]

private theorem fr_identity
    (hX : ∀ i, ∑ k, (X i k)^2 = 1) (hR : ∀ i, ∑ k, (R i k)^2 = 1)
    (hs : ∀ k l, (∑ i, X i k * R i l) = ∑ i, X i l * R i k) :
    frIP X R = 44/3 - 11 * frD X R / 6 + frSq (frA X + frA R - frP X R) / 8 := by
  have ht := fr_trace_sum X R hX hR
  have hC : frSq (frC X R + frC X R) = 4 * frSq (frC X R) := by
    simp only [frSq, Pi.add_apply, mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  rw [← fr_align X R hs, fr_sq_shift, fr_trace_difference X R _ ht] at hC
  rw [fr_ip_sq]
  linarith only [hC]

/-- For every chosen site, retaining just that site's PSD contribution gives
an upper bound for the common linear row. No displacement cutoff is needed. -/
theorem fr_bound
    (hX : ∀ i, ∑ k, (X i k)^2 = 1) (hR : ∀ i, ∑ k, (R i k)^2 = 1)
    (hs : ∀ k l, (∑ i, X i k * R i l) = ∑ i, X i l * R i k)
    (ha : frSq (frA X) ≤ 0.28273^2) (hg : frSq (frA R) ≤ 0.035592)
    (he : ∀ j, 0 ≤ frEta X R j) (i : Fin 11) :
    frIP X R ≤ frF (frD X R) (frEta X R i) := by
  have hp : frEta X R i ≤ frDot (frP X R) (frA R + frDiag 0.11217) := by
    rw [fr_dot_P]
    exact single_le_sum (f := frEta X R) (fun j _ => he j) (mem_univ i)
  rw [fr_dot_add, fr_dot_diag, fr_tr_P] at hp
  have ht := fr_trace_sum X R hX hR
  have hy := fr_sq_young (frA X) (frA R - frP X R + frDiag (frD X R/3))
  rw [← add_assoc, ← add_sub_assoc, fr_sq_shift, fr_trace_difference X R _ ht,
      fr_sq_shift, fr_trace_difference X R _ (fr_tr_zero R hR), fr_sq_sub (frA R)] at hy
  rw [fr_identity X R hX hR hs]
  unfold frF
  linarith only [hy, ha, hg, fr_sq_P X R, hp]

/-- At large displacement, PSD of the aligned cross frame directly controls
the quadratic term via 3‖H-P‖² + 4⟨P,H-P⟩ + ‖P+H‖² = 4‖H‖². -/
theorem fr_large
    (hX : ∀ i, ∑ k, (X i k)^2 = 1) (hR : ∀ i, ∑ k, (R i k)^2 = 1)
    (hs : ∀ k l, (∑ i, X i k * R i l) = ∑ i, X i l * R i k)
    (ha : frSq (frA X) ≤ 0.28273^2) (hg : frSq (frA R) ≤ 0.035592)
    (hpsd : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ k, ∑ l, v k * v l * (∑ i, X i k * R i l))
    (hd : 3 ≤ frD X R) :
    frIP X R ≤ 13.81545 := by
  have hc : 0 ≤ frDot (frP X R) (frC X R) := by
    rw [fr_dot_P]
    exact sum_nonneg fun i _ => hpsd (fun k => X i k - R i k)
  have hp : 0 ≤ frDot (frP X R) (frA X + frA R - frP X R + frDiag (22/3)) := by
    rw [fr_align X R hs, fr_dot_add]
    exact add_nonneg hc hc
  rw [fr_dot_add, fr_dot_sub_self, fr_dot_diag, fr_tr_P] at hp
  have hn : 0 ≤ frSq (frP X R + (frA X + frA R)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  rw [fr_sq_add] at hn
  rw [fr_identity X R hX hR hs, fr_sq_sub]
  linarith only [hn, hp, hd, fr_sq_young (frA X) (frA R), ha, hg]

end
end Thomson.R731
#print axioms Thomson.R731.fr_bound
#print axioms Thomson.R731.fr_large
