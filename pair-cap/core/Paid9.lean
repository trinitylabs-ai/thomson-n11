import CapFront
import HarmonicTargetSound
import Bill9
namespace Thomson.Radix.Fan.Pay9
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive : U9.Nonneg DX U9.kernel := by
  intro p m e hp
  exact checked_arm hp.unit e Stage9.linked Trace9.bound Trace9.traced len
    (by decide : 15 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.Pay9
#print axioms Thomson.Radix.Fan.Pay9.positive
