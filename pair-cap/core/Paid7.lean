import CapFront
import HarmonicTargetSound
import Bill7
namespace Thomson.Radix.Fan.Pay7
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive : U7.Nonneg DX U7.kernel := by
  intro p m e hp
  exact checked_arm hp.unit e Stage7.linked Trace7.bound Trace7.traced len
    (by decide : 17 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.Pay7
#print axioms Thomson.Radix.Fan.Pay7.positive
