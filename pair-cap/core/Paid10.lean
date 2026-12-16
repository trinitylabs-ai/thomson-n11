import CapFront
import HarmonicTargetSound
import Bill10
namespace Thomson.Radix.Fan.Pay10
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive : U10.Nonneg DX U10.kernel := by
  intro p m e hp
  exact checked_arm hp.unit e Stage10.linked Trace10.bound Trace10.traced len
    (by decide : 13 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.Pay10
#print axioms Thomson.Radix.Fan.Pay10.positive
