import PriceNull
namespace Thomson.Radix.Free
open Collection B6 Mixed
def wideCross (k : Nat) (a b : Arm) (j : Vec) : Prop :=
  0 < a.1 ∧ 0 < b.1 ∧ a.2.all (fun t => canD t.1) = true ∧
    b.2.all (fun t => canT t.1) = true ∧
    j.all (fun t => decide (t.1 ≤ 50)) = true ∧
    certificate (2^k) (common a b) j ∧
    certificate (2^k) (push (toNu polar) j) []
instance (k : Nat) (a b : Arm) (j : Vec) : Decidable (wideCross k a b j) := by unfold wideCross; infer_instance
end Thomson.Radix.Free
