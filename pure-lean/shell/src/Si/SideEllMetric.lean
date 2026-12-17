import ShellPhysicalKLPhysical

namespace Thomson.PackedShell.EllMetric
open Finset Thomson.DelaunayHandoff.ShellPhysical
open Frame33 Frame33.KL Domain
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
abbrev Mat := Fin 4 → Fin 4 → ℤ
def delta (p : Entry) (A : Mat) (i j : Fin 4) : ℤ :=
  loZ (kBin p i j) + (if i = j then 1099511627666 else 0) - 268435456 * A i j
def debit (p : Entry) (A : Mat) (i j : Fin 4) : ℤ :=
  if i = j then 0 else max 0 (max (-delta p A i j) (hiZ (kBin p i j) - 268435456 * A i j))
def charge (p : Entry) (A : Mat) (i : Fin 4) : ℤ :=
  ∑ j, (debit p A i j + debit p A j i)
def validM (p : Entry) (A : Mat) : Prop := ∀ i, charge p A i ≤ 2 * delta p A i i
instance (p : Entry) (A : Mat) : Decidable (validM p A) := by unfold validM; infer_instance
noncomputable section
def form (A : Mat) (x : Fin 4 → ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j : ℝ) / 4096 * x i * x j

theorem one {p : Entry} (ok : KL.valid p) {A : Mat} (h : validM p A)
    (x : Fin 4 → ℝ) (i j : Fin 4) :
    (A i j:ℝ) / 4096 * x i * x j +
      (if i = j then (charge p A i:ℝ) * x i ^ 2 else 0) / 2199023255552 ≤
    x i * (K p i j * x j) + (debit p A i j:ℝ) * (x i ^ 2 + x j ^ 2) / 2199023255552 := by
  have hh := K_bounds ok i j
  unfold Domain.bounds at hh
  by_cases he : i = j
  · subst j
    have hc := Int.cast_le (R:=ℝ) |>.mpr (h i)
    simp only [delta, if_true, G, Domain.lambda] at hh hc
    push_cast at hh hc
    have hx : (A i i:ℝ)/4096 + (charge p A i:ℝ)/2199023255552 ≤ K p i i := by
      linarith only [hc,hh.1]
    have hm := mul_le_mul_of_nonneg_right hx (sq_nonneg (x i))
    simp only [debit, if_true, Int.cast_zero]
    linarith only [hm]
  · have hl : -delta p A i j ≤ debit p A i j := by
      simp only [debit, if_neg he]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hu : hiZ (kBin p i j) - 268435456 * A i j ≤ debit p A i j := by
      simp only [debit, if_neg he]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hl' := Int.cast_le (R:=ℝ) |>.mpr hl
    have hu' := Int.cast_le (R:=ℝ) |>.mpr hu
    simp only [delta, if_neg he, G] at hl' hh
    push_cast at hl' hu' hh
    have hlo : 0 ≤ (debit p A i j:ℝ) + 1099511627776 * (K p i j - (A i j:ℝ)/4096) := by
      linarith only [hl',hh.1]
    have hhi : 0 ≤ (debit p A i j:ℝ) - 1099511627776 * (K p i j - (A i j:ℝ)/4096) := by
      linarith only [hu',hh.2]
    simp only [if_neg he]
    linarith only [mul_nonneg hlo (sq_nonneg (x i + x j)),
      mul_nonneg hhi (sq_nonneg (x i - x j))]

theorem offset_eq (p : Entry) (A : Mat) (x : Fin 4 → ℝ) :
    (∑ i, ∑ j, (if i = j then (charge p A i:ℝ) * x i ^ 2 else 0) / 2199023255552) =
      ∑ i, ∑ j, (debit p A i j:ℝ) * (x i ^ 2 + x j ^ 2) / 2199023255552 := by
  simp only [← Finset.sum_div, Finset.sum_ite_eq, Finset.mem_univ, if_true, charge,
    Int.cast_sum, Int.cast_add, Finset.sum_mul, add_mul, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (debit p A j i:ℝ) * x i ^ 2)]

theorem dominated {p : Entry} (ok : KL.valid p) {A : Mat} (h : validM p A)
    (x : Fin 4 → ℝ) : form A x ≤ Domain.price p x := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => one ok h x i j))
  simp only [Finset.sum_add_distrib] at hs
  rw [offset_eq] at hs
  unfold form Domain.price
  simp only [Finset.mul_sum]
  exact le_of_add_le_add_right hs

theorem divided {p : Entry} (ok : KL.valid p) {A : Mat} (h : validM p A)
    (v : Fin 19 → ℝ) {b : ℝ} (hb : 0 < b) (hs : (∑ i,v i^2) ≤ b^2) :
    form A (fun i => project p v i / b) ≤ 1 := by
  have hq := (div_le_one (by positivity : 0 < b^2)).mpr
    ((dominated ok h _).trans ((minimal ok v).trans hs))
  refine le_trans (le_of_eq ?_) hq
  unfold form
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
end
end Thomson.PackedShell.EllMetric
#print axioms Thomson.PackedShell.EllMetric.divided
