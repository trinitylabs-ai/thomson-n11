import CapFront
import HarmonicTargetSound
import Bill8
namespace Thomson.Radix.Fan.Pay8
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive : U8.Nonneg DX U8.kernel := by
  intro p m e hp
  exact checked_arm hp.unit e Stage8.linked Trace8.bound Trace8.traced len
    (by decide : 15 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.Pay8
#print axioms Thomson.Radix.Fan.Pay8.positive
