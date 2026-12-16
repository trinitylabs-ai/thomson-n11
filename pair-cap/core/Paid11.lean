import CapFront
import HarmonicTargetSound
import Bill11
namespace Thomson.Radix.Fan.Pay11
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive : U11.Nonneg DX U11.kernel := by
  intro p m e hp
  exact checked_arm hp.unit e Stage11.linked Trace11.bound Trace11.traced len
    (by decide : 13 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.Pay11
#print axioms Thomson.Radix.Fan.Pay11.positive
