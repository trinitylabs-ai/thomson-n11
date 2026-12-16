import CapFront
import HarmonicTargetSound
import Bill6
namespace Thomson.Radix.Fan.Pay6
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive : ∀ {p : Config} {m : ℝ} {e : Edge}, Support loose p m e → 0 ≤ price (DX p e) Collection.B6.kernel := by
  intro p m e hp
  exact checked_arm hp.unit e Stage6.linked Trace6.bound Trace6.traced len
    (by decide : 17 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.Pay6
#print axioms Thomson.Radix.Fan.Pay6.positive
