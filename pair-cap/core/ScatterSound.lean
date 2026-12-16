import Scatter
namespace Thomson.Scatter
set_option maxHeartbeats 1000000

theorem atNode {f : Nat → Nat} {s : Nat} {t : Tree}
    (h : matchesAt f s t = true) (w : Nat) (v : Nat → Nat) :
    val w v t <<< (w*s) = ((order t).map fun j => v j <<< (w*f j)).sum := by
  induction t generalizing s with
  | one i =>
    simp only [matchesAt,beq_iff_eq] at h
    simp only [order,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,val,h]
  | join d u t hu ht =>
    rw [matchesAt,Bool.and_eq_true] at h
    rw [order,List.map_append,List.sum_append,← hu h.1,← ht h.2,val]
    simp only [Nat.shiftLeft_eq,Nat.mul_add,Nat.add_mul,Nat.pow_add, Nat.mul_assoc,
      Nat.mul_comm (2^(w*d)) (2^(w*s))]

theorem keep_sum {l r : List Nat} (h : l.Perm r) : l.sum = r.sum := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [List.sum_cons,ih]
  | swap x y t => simp only [List.sum_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem realize {n : Nat} {f : Nat → Nat} {g : Plan} (h : good n g f = true)
    (w : Nat) (v : Nat → Nat) :
    gather w g v = ((List.range n).map fun j => v j <<< (w*f j)).sum := by
  rw [good,Bool.and_eq_true,beq_iff_eq] at h
  rw [gather,atNode h.1,← h.2]
  exact (keep_sum ((List.mergeSort_perm (order g.t) _).map (fun j => v j <<< (w*f j)))).symm

end Thomson.Scatter
#print axioms Thomson.Scatter.realize
