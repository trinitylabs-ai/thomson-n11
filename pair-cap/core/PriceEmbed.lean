import PairModelMerge
import PairModelInvoice

namespace Thomson.Radix.Free
open Collection Thomson.FixedRows.Unconditional
def lift14 (i : Nat) :=
  if i ≤ 15 then i else if i ≤ 162 then i+2 else if i ≤ 2147 then i+59
  else if i ≤ 2177 then i+1757 else 3935
def embed (g : Nat → Nat) (a : Vec) := a.map fun z => (g z.1,z.2)
def pays (x : Arm) (a : Invoice) :=
  0 < x.1 ∧ 0 < a.debitDen ∧
  ((mass x.2:Int) * a.debitDen) ≤ a.debitNum * x.1
instance (x : Arm) (a : Invoice) : Decidable (pays x a) := by unfold pays;infer_instance
end Thomson.Radix.Free
