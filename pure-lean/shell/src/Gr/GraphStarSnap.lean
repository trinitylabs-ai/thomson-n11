import Trace725
import Pad
/- A single contraction works for all four formats. The off-diagonal
   factor is shrunk uniformly. The resulting matrix is a convex combination
   of the verified matrix and its (nonnegative) diagonal. No second PSD
   factorization and no factorwise rounding assumption. -/
namespace Thomson.Label725.IntTrace
open Finset
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 18000
set_option Elab.async false
variable {m : ℕ}

def Good (A : Fin m → Fin m → ℤ) (d : ℤ) :=
  ∀ x, 0 ≤ LocalPSD.quad (Svec.phys A) x + ∑ i, (d:ℝ)/Svec.Q * x i ^ 2

theorem unpad (r : ℕ) (A : Fin m → Fin m → ℤ) (d : ℤ)
    (h : ∀ x, 0 ≤ LocalPSD.quad (Pad.mat r (Svec.phys A)) x +
      ∑ i, Pad.vec r (fun _ : Fin m => (d:ℝ)/Svec.Q) i * x i ^ 2) :
    Good A d := by
  intro x
  have ok := h (Pad.vec r x)
  simpa only [LocalPSD.quad,Fin.sum_univ_add, Pad.mat, Pad.vec, Fin.addCases_left,
    Fin.addCases_right, zero_mul,mul_zero,Finset.sum_const_zero, add_zero] using ok

def coeff (A : Fin m → Fin m → ℤ) (d : ℤ) (i j : Fin m) : ℤ :=
  if i = j then (A i j + d) * Svec.K else A i j * Svec.R

def amount (A : Fin m → Fin m → ℤ) (d : ℤ) (T : Kernel) :=
  ∑ i, ∑ j, (coeff A d i j : ℝ) * T i.val j.val

theorem diag {A : Fin m → Fin m → ℤ} {d : ℤ} (h : Good A d) (i : Fin m) :
    0 ≤ Svec.phys A i i + (d:ℝ)/Svec.Q := by
  have z := h (fun j => if j = i then 1 else 0)
  simpa [LocalPSD.quad,ite_mul,mul_ite] using z

theorem positiveDiag {T : Kernel} (h : Columns T) (i : ℕ) : 0 ≤ T i i := by
  induction h with
  | vec x => exact mul_self_nonneg _
  | plus _ _ hx hy => exact add_nonneg hx hy
  | times ht _ hx => exact mul_nonneg ht hx

theorem positive {A : Fin m → Fin m → ℤ} {d : ℤ}
    (h : Good A d) {T : Kernel} (hc : Columns T) : 0 ≤ amount A d T := by
  let a : ℝ := Svec.R / Real.sqrt (1/2)
  have hs : 0 < Real.sqrt (1/2) := by positivity
  have ha : 0 ≤ a := div_nonneg (by norm_num [Svec.R]) hs.le
  have he : a ≤ Svec.K := (div_le_iff₀ hs).mpr Svec.enclosure.1
  have hq : 0 < Svec.Q := by norm_num [Svec.Q]
  have har : a*Real.sqrt (1/2) = Svec.R := div_mul_cancel₀ _ hs.ne'
  have ht := trace_sound _ (fun _ => (d:ℝ)/Svec.Q) h T hc
  have hg : 0 ≤ ∑ i : Fin m, (Svec.phys A i i + (d:ℝ)/Svec.Q) * T i.val i.val :=
    sum_nonneg fun i _ => mul_nonneg (diag h i) (positiveDiag hc _)
  refine (add_nonneg (mul_nonneg (mul_nonneg ha hq.le) ht)
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr he) hq.le) hg)).trans_eq ?_
  rw [priceTrace,amount,mul_add]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have off : ∀ j : Fin m, a * Svec.Q * (Svec.phys A i j * T i.val j.val) +
      (if i = j then a * Svec.Q * ((d:ℝ) / Svec.Q * T i.val i.val) +
        ((Svec.K:ℝ)-a)*Svec.Q*((Svec.phys A i i+(d:ℝ)/Svec.Q)*T i.val i.val)
       else 0) = (coeff A d i j:ℝ) * T i.val j.val := by
    intro j
    by_cases hij : i = j
    · subst j
      simp only [Svec.phys,coeff,ite_true,Int.cast_mul,Int.cast_add]
      field_simp
      <;> ring
    · simp only [Svec.phys,coeff,if_neg hij,add_zero,Int.cast_mul]
      rw [← har]
      field_simp
  have hh := congrArg (fun f : Fin m → ℝ => ∑ j, f j) (funext off)
  simpa [Finset.sum_add_distrib,add_assoc] using hh
end
end Thomson.Label725.IntTrace
#print axioms Thomson.Label725.IntTrace.positive
#print axioms Thomson.Label725.IntTrace.unpad
