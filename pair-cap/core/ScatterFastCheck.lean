import ScatterSound
namespace Thomson.Scatter
set_option maxHeartbeats 1100000
def seen : Tree → Nat
  | .one i => 2^i
  | .join _ l r => seen l ||| seen r
def count : Tree → Nat
  | .one _ => 1
  | .join _ l r => count l + count r
def fast (n : Nat) (g : Plan) (f : Nat → Nat) :=
  matchesAt f g.offset g.t && count g.t == n && seen g.t == 2^n-1

theorem listed (t : Tree) (i : Nat) : (seen t).testBit i = true ↔ i ∈ order t := by
  induction t with
  | one j => simp [seen,order,Nat.testBit_two_pow,eq_comm]
  | join d x y h k => simp [seen,order,Nat.testBit_or,h,k]
theorem counted (t : Tree) : (order t).length = count t := by
  induction t <;> simp_all [order,count]

theorem permutation {l r : List Nat} (h : l.Nodup) (hle : l ⊆ r)
    (hn : l.length = r.length) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    simp only [List.length_nil,eq_comm (a:=0),List.length_eq_zero_iff] at hn
    rw [hn]
  | cons i l ih =>
    have hi := hle (List.mem_cons_self (a:=i))
    have hp := List.perm_cons_erase hi
    obtain ⟨hi',hh⟩ := List.nodup_cons.mp h
    apply List.Perm.trans _ hp.symm
    apply List.Perm.cons
    refine ih hh ?_ ?_
    · intro j hj
      have hji : j ≠ i := fun e => hi' (e ▸ hj)
      exact (List.mem_erase_of_ne hji).mpr (hle (List.mem_cons_of_mem i hj))
    · rw [List.length_erase_of_mem hi,← hn,List.length_cons]
      omega

theorem fast_realize {n : Nat} {f : Nat → Nat} {g : Plan} (h : fast n g f = true)
    (w : Nat) (v : Nat → Nat) :
    gather w g v = ((List.range n).map fun j => v j <<< (w*f j)).sum := by
  simp only [fast,Bool.and_eq_true,beq_iff_eq] at h
  have he : (List.range n).Perm (order g.t) := by
    refine permutation List.nodup_range ?_ (by rw [List.length_range,counted,h.1.2])
    intro j hj
    rw [← listed,h.2,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact List.mem_range.mp hj
  rw [gather,atNode h.1.1]
  exact (keep_sum (he.map _)).symm

end Thomson.Scatter
#print axioms Thomson.Scatter.fast_realize
