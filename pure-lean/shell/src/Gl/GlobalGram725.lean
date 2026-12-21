import GramLite725
import Svec

namespace GlobalGram
open Finset
set_option Elab.async true
set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

def A (b : Block) (i j : Fin b.n) := read b i.val j.val
def L (b : Block) (i j : Fin b.n) := x b i.val j.val
theorem Asym (b : Block) (i j : Fin b.n) : A b i j = A b j i := by
  unfold A read
  rw [max_comm i.val j.val,min_comm i.val j.val]

theorem cancel (a z : Nat → Nat) (n : Nat) :
    Int.ofNat (Kronecker.dot n a z) + Int.ofNat (n*offset*offset) -
      Int.ofNat ((Kronecker.dot n a (fun _ => 1) + Kronecker.dot n z (fun _ => 1))*offset)
      = ∑ k ∈ range n, ((a k : ℤ) - (offset:ℤ)) * ((z k : ℤ) - (offset:ℤ)) := by
  change ((Kronecker.dot n a z : ℕ) : ℤ) + ((n*offset*offset : ℕ) : ℤ) -
      (((Kronecker.dot n a (fun _ => 1) + Kronecker.dot n z (fun _ => 1))*offset : ℕ) : ℤ)
      = _
  induction n with
  | zero => simp [Kronecker.dot]
  | succ n ih =>
    simp only [Kronecker.dot,Finset.sum_range_succ]
    rw [← ih]
    push_cast
    ring

theorem dot_ok (b : Block) (hn : b.n ≤ 70) (i j : Fin b.n) :
    dot b i.val j.val = Svec.prod (L b) i j := by
  unfold dot mass
  rw [raw b hn, cancel]
  unfold Svec.prod Svec.total L x
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem fee_ok (b : Block) (hn : b.n ≤ 70) (i j : Fin b.n) :
    fee b i.val j.val = Svec.cost (A b) (L b) i j := by
  unfold fee Svec.cost
  dsimp only
  rw [dot_ok b hn]
  have abs_eq (v : ℤ) : ab v = |v| := Int.natCast_natAbs v
  simp only [← Fin.ext_iff, abs_eq]
  <;> rfl

theorem charge_ok (b : Block) (hn : b.n ≤ 70) (i j : Fin b.n) :
    charge b i.val j.val = Svec.cost (A b) (L b) i j := by
  unfold charge
  split
  · rw [fee_ok b hn]
    have hp : Svec.prod (L b) j i = Svec.prod (L b) i j := by
      unfold Svec.prod
      congr 1
      funext t
      exact mul_comm _ _
    unfold Svec.cost
    dsimp only
    rw [hp,Asym b j i]
    by_cases h : i = j
    · subst j; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · exact fee_ok b hn i j

def Good (b : Block) : Prop := ∀ v : Fin b.n → ℝ,
  0 ≤ LocalPSD.quad (Svec.phys (A b)) v + ∑ i, ((Int.ofNat b.reserve : ℤ) : ℝ) / Svec.Q * v i ^ 2

theorem sound (b : Block) (h : check b = true) : Good b := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨le,ht⟩ := h
  refine Svec.sound (A b) (L b) (fun _ => Int.ofNat b.reserve) (Asym b) ?_
  intro i
  have z : ((List.range b.n).map (charge b i.val)).sum ≤ Int.ofNat b.reserve * K :=
    of_decide_eq_true (List.all_eq_true.mp ht i.val (List.mem_range.mpr i.isLt))
  have indices : (List.finRange b.n).map Fin.val = List.range b.n := by
    apply List.ext_getElem <;> simp
  rw [← indices,List.map_map] at z
  unfold Svec.total
  change ((List.finRange b.n).map (fun j => charge b i.val j.val)).sum ≤ _ at z
  simp only [charge_ok b le] at z
  exact z
end GlobalGram
#print axioms GlobalGram.dot_ok
#print axioms GlobalGram.sound
