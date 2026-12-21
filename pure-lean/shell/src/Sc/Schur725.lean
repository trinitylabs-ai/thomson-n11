import SocData725
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ExactSoc
open Finset
set_option Elab.async true
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
noncomputable section

theorem cast_mag (t : Tail) (i : ℕ) :
    ((mag t i * mag t i : ℕ) : ℝ) = (val t i : ℝ)^2 := by
  unfold val
  rw [show Int.ofNat (mag t i) = ((mag t i : Nat) : Int) from rfl]
  split <;> push_cast <;> ring

theorem cast_norm (t : Tail) (n : ℕ) :
    ((((List.range n).map (fun i => mag t i * mag t i)).sum : ℕ) : ℝ) =
      ∑ i ∈ range n, (val t i : ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,
      List.sum_singleton,Nat.cast_add,ih,cast_mag,Finset.sum_range_succ]

theorem dual {r : Record} (hr : r ∈ rows) {t : Tail} (ht : t ∈ r.ch) :
    ∑ i ∈ range t.n, (val t i : ℝ)^2 ≤ (r.p : ℝ)*t.q := by
  have h := (accepts r (List.all_eq_true.mp all402.2 r hr)).2.2 t ht
  rw [← cast_norm]
  exact_mod_cast h

theorem nonneg {u v z : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : z^2 ≤ u*v) :
    0 ≤ u+v+2*z := by
  by_contra! h
  have hh : 0 < (u+v+2*z) * (2*z-u-v) :=
    mul_pos_of_neg_of_neg h (by linarith only [hu,hv,h])
  linarith only [hh,hz,sq_nonneg (u-v)]

def price (r : Record) (t : Tail) (s d : ℝ) (a : ℕ → ℝ) :=
  ((r.p:ℝ)*s + (t.q:ℝ)*d + 2*(∑ i ∈ range t.n, (val t i : ℝ)*a i)) / (r.d:ℝ)

theorem sound {r : Record} (hr : r ∈ rows) {t : Tail} (ht : t ∈ r.ch)
    {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d) (a : ℕ → ℝ)
    (ha : ∑ i ∈ range t.n, (a i)^2 ≤ s*d) :
    0 ≤ price r t s d a := by
  have z := sum_mul_sq_le_sq_mul_sq (range t.n) (fun i => (val t i : ℝ)) a
  have q : 0 ≤ ∑ i ∈ range t.n, (a i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have h := z.trans (mul_le_mul (dual hr ht) ha q (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply nonneg (mul_nonneg (Nat.cast_nonneg _) hs) (mul_nonneg (Nat.cast_nonneg _) hd)
  exact h.trans_eq (by ring)
end
end ExactSoc
#print axioms ExactSoc.dual
#print axioms ExactSoc.sound
