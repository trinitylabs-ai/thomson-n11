import HarmonicTargetSound
import S2Bill
namespace Thomson.Radix.Fan.S2Pay
open Thomson.PairModel Thomson.PairEdge Thomson.FixedRows.B6 Collection Collection.B6 Pay5
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
theorem positive (p : Config) (hs : OnUnitSphere p) (e : Edge) :
    0 ≤ price (DX p e) kernel := by
  exact checked_arm hs e Stage5.linked Trace5.bound Trace5.traced len
    (by decide : 17 ≤ 20) sparse checked bill
end
end Thomson.Radix.Fan.S2Pay
#check Thomson.Radix.Fan.S2Pay.positive
#print axioms Thomson.Radix.Fan.S2Pay.positive
