import EarlyJetJointApply
namespace Thomson.EarlyJet.Kro.Joint.Bank
open Finset Packet Packed
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 5600

theorem pad_zero (i : C) :
    Thomson.Radix.Panel.read lane bits pad i.val = 0 := by
  have h : ∀ j : C, Thomson.Radix.Panel.read lane bits pad j.val = 0 := by decide +kernel
  exact h i

theorem value_copy (v : ℤ × Kro.Vec) (x : ℕ) (u : Dir) (t : ℝ) :
    charge (copy v x) u t = t^2*(R:ℝ)^2*((v.1:ℝ) * (factor u x)^2) := by
  have h (p : C) : lookup (copy v x) p.val = 0 := by
    rw [lookup,if_pos p.isLt]; exact pad_zero p
  have h₁ : var (copy v x) u = 0 := by simp only [var,h,Int.cast_zero,zero_mul,sum_const_zero]
  rw [charge,h₁,zero_add,factor]
  change (v.1:ℝ)*(t*flat2 u (slot x))^2 = _
  have hp := Rpos
  field_simp

theorem from_copy (u : Dir) (t : ℝ) (a : Hints) (l : List ℕ) :
    ((combine a l).map (fun x => charge x u t)).sum = t^2*(R:ℝ)^2*value u a.g l := by
  unfold combine value
  rw [List.map_map]
  induction a.g.zip l with
  | nil => simp
  | cons z l ih =>
    simp only [List.map_cons,List.sum_cons,Function.comp_apply,value_copy,mul_add]
    rw [ih]

def values (a : S → S → Hints) (b : S → S → List ℕ) (u : Dir) (e : PairRow) :=
  value u (a e.i e.j).g (b e.i e.j)
theorem from_aux (u : Dir) (t : ℝ) (a : S → S → Hints)
    (b : S → S → List ℕ) (l : List PairRow) :
    ((aux a b l).map (fun x => charge x u t)).sum =
      t^2*(R:ℝ)^2 * Packed.fold l (values a b u) := by
  induction l with
  | nil => simp [aux,Packed.fold]
  | cons z l ih =>
    rw [aux,List.flatMap_cons,List.map_append,List.sum_append]
    rw [sourceCols,from_copy]
    rw [aux] at ih
    rw [ih,Packed.fold,Packed.fold,List.map_cons,List.sum_cons,mul_add]
    rfl

theorem negative (u : Dir) (t : ℝ) (f : List (ℕ × ℕ)) :
    ((bonus f).map (fun x => charge x u t)).sum ≤ 0 := by
  induction f with
  | nil => simp [bonus]
  | cons x f ih =>
    rw [bonus,List.map_cons,List.map_cons,List.sum_cons]
    exact add_nonpos (by simp only [charge,Int.cast_neg,Int.cast_one,neg_one_mul]
                         exact neg_nonpos.mpr (sq_nonneg _)) ih

theorem credit (a : S → S → Hints) (b : S → S → List ℕ) (f : List (ℕ × ℕ))
    (u : Dir) (t : ℝ) {g : List ℕ}
    (hv : valid (aux a b data ++ bonus f)) (hc : Complete (aux a b data ++ bonus f) 0 g) :
    eval (fetch g) u t / (R:ℝ)^2 ≤ t^2 * Packed.total (values a b u) := by
  rw [via u t hv hc,List.map_append,List.sum_append,from_aux]
  rw [div_le_iff₀ (pow_pos Rpos _),Packed.total]
  linarith only [negative u t f]
end
end Thomson.EarlyJet.Kro.Joint.Bank
