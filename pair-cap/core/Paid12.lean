import CapFront
import HarmonicTargetSound
import Bill12
namespace Thomson.Radix.Fan.Pay12
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive : U12.Nonneg DX U12.kernel := by
  intro p m e hp
  exact checked_arm hp.unit e Stage12.linked Trace12.bound Trace12.traced len
    (by decide : 13 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.Pay12
#print axioms Thomson.Radix.Fan.Pay12.positive
