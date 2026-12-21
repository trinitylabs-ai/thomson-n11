import S2Core

namespace Thomson.R731.Sq.Cold725
open Thomson.Radix Thomson.Radix.Collection
set_option maxRecDepth 45000
set_option maxHeartbeats 34000000

def fourFee : Nat := 6185428
def threeFee : Nat := 48054
def fine (d c : Nat) (v : List Arm) :=
  (0 < d ∧ v.all (per d) = true ∧ mass (merge d v) * 1000000000000000 ≤ d * c)
instance (d c : Nat) (v : List Arm) : Decidable (fine d c v) := by
  unfold fine; infer_instance

end Thomson.R731.Sq.Cold725
