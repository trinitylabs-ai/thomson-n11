import PairModelMixedRaw
/-! Reusable checks. Only four vector prices and the junction vary across windows.
All slots below are in the largest (16,24) layout, including embedded 14-arm prices. -/
namespace Thomson.Radix.Free
open Collection B6 Mixed
def common (a b : Arm) : Vec :=
  scale b.1 (push (sendD powers) a.2) ++
    scale ((2:Int)^16*a.1) (b.2.map fun z => (sendT z.1,z.2))
def zeroMass (v : Arm) : Prop :=
  v.2.all (fun a => massAllowed a.1) = true ∧
    certificate (2^256) (v.2.map fun a => (massKey a.1,a.2)) []
def zeroChord (v : Arm) : Prop :=
  v.2.all (fun a => chordAllowed a.1) = true ∧ certificate (2^256) (chordVec v.2) []
def zeroCross (a b : Arm) (j : Vec) : Prop :=
  0 < a.1 ∧ 0 < b.1 ∧ a.2.all (fun t => canD t.1) = true ∧
    b.2.all (fun t => canT t.1) = true ∧
    j.all (fun t => decide (t.1 ≤ 50)) = true ∧
    certificate (2^256) (common a b) j ∧
    certificate (2^256) (push (toNu polar) j) []
instance (v : Arm) : Decidable (zeroMass v) := by unfold zeroMass; infer_instance
instance (v : Arm) : Decidable (zeroChord v) := by unfold zeroChord; infer_instance
instance (a b : Arm) (j : Vec) : Decidable (zeroCross a b j) := by unfold zeroCross; infer_instance
end Thomson.Radix.Free
