import PairModelKronBlend

namespace Thomson.Radix.Kron
open Mixed
def siteSlot (i : Nat) := Four.tag24 (tripD i).1 (tripD i).2.1 (tripD i).2.2
def Sites (q : Nat) (u : Vec) (t : Collection.Arm) : Prop :=
  0 < q ∧ t.2.all (fun a => canD a.1 && a.1 ≤ 221) = true ∧
  Ideal.agrees (scale t.1 u)
    (scale q (Ideal.sorted 9 (t.2.map (fun a => (siteSlot a.1,a.2)))))
instance (q : Nat) (u : Vec) (t : Collection.Arm) : Decidable (Sites q u t) := by
  unfold Sites;infer_instance

def opposite (t : Collection.Arm) : Collection.Arm := (t.1,scale (-1) t.2)

end Thomson.Radix.Kron
