import ParityInputs
namespace Thomson.Frame33.Parity
open Norm
set_option maxHeartbeats 34000000
set_option maxRecDepth 42000
def TightMatch (m : Map) (o : Move) (d : D) : Prop :=
  ∀ i k, absZ (gap o i k) * 5000000 ≤ width o i ∧
    total (fun j => (row m o d i k j)^2) * 3000000^2 ≤ (width o i * m.den)^2
instance (m : Map) (o : Move) (d : D) : Decidable (TightMatch m o d) :=
  by unfold TightMatch; infer_instance

#time theorem tightMatch0 : TightMatch change move0 0 := by decide +kernel
#print axioms tightMatch0
#time theorem tightMatch1 : TightMatch change move1 1 := by decide +kernel
#print axioms tightMatch1
#time theorem tightMatch2 : TightMatch change move2 2 := by decide +kernel
#print axioms tightMatch2
#time theorem tightMatch3 : TightMatch change move3 3 := by decide +kernel
#print axioms tightMatch3
end Thomson.Frame33.Parity
