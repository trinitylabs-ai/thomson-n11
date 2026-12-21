import GraphStarBounds
import BatchPairBridge

/- The checker only rounds a signed residual *after* adding every contribution
   to one slot. A repeated slot is allowed, at the cost of a weaker estimate. -/
namespace Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
open Thomson.DelaunayHandoff ThreePhysicalGraphs Thomson.Radix Thomson.Radix.Collection
noncomputable section
set_option maxHeartbeats 3200000
set_option Elab.async false

structure Scale where
  width : ℕ
  positive : 0 < width
  coord : ℕ → Slot
  magnitude : ℕ → ℕ

def applySlot (t : Scale) (p : Config) (n : ℕ → Dir) : ℕ → ℝ
 | 0 => 1
 | i+1 => (t.coord i).atPoint p n

def available (d : Packet) (t : Scale) : Vec → Bool
 | [] => true
 | (0,_)::v => available d t v
 | (j+1,_)::v => (t.coord j).ok d.domain t.width (t.magnitude j) && available d t v

def debit (t : Scale) : Vec → ℤ
 | [] => 0
 | (0,a)::v => a*t.width + debit t v
 | (j+1,a)::v => |a| * (t.magnitude j) + debit t v

theorem debit_bound {p : Config} {d : Packet} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    (t : Scale) (v : Vec) (hv : available d t v = true) :
    Thomson.Radix.value (applySlot t p n) v * (t.width:ℝ) ≤ (debit t v:ℝ) := by
  induction v with
  | nil => simp [Thomson.Radix.value,debit]
  | cons a v ih =>
    obtain ⟨j,c⟩ := a
    cases j with
    | zero =>
      rw [Thomson.Radix.value,applySlot,mul_one,add_mul,debit,Int.cast_add,Int.cast_mul,Int.cast_natCast]
      exact add_le_add le_rfl (ih hv)
    | succ j =>
      rw [available,Bool.and_eq_true] at hv
      have hs := (t.coord j).sound hp hn hd hv.1
      have h := mul_le_mul_of_nonneg_left hs (abs_nonneg (c:ℝ))
      rw [Thomson.Radix.value,applySlot,add_mul,debit,Int.cast_add,Int.cast_mul,
        Int.cast_natCast,Int.cast_abs]
      refine add_le_add ?_ (ih hv.2)
      rw [←mul_assoc,←abs_mul] at h
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans h

def check (d : Packet) (t : Scale) (den : ℕ) (rows : List Arm) : Bool :=
  let v := merge den rows
  decide (0 < den) && rows.all (per den) && available d t v && decide (debit t v ≤ 0)

theorem checks {p : Config} {d : Packet} {n : ℕ → Dir}
    (hp : physical p Face725) (hn : fit p n) (hd : Supports p d.domain)
    (t : Scale) {den : ℕ} {rows : List Arm} (h : check d t den rows = true) :
    total (applySlot t p n) rows ≤ 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := debit_bound hp hn hd t (merge den rows) h.1.2
  rw [merge_eval _ _ _ h.1.1.2] at e
  have h0 := e.trans (show (debit t (merge den rows):ℝ) ≤ 0 by exact_mod_cast h.2)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr h.1.1.1 : (0:ℝ) < den)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr t.positive : (0:ℝ) < t.width)
  rw [mul_zero,zero_mul]
  exact h0
end
end Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger
#print axioms Thomson.Graph18.Joined.CorridorQ.Physical725.Reprice.Ledger.checks
