import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_26_52 : List Nat := [prismNat% 60000000110026,prismNat% 60000000110027,prismNat% 60000000110028,prismNat% 60000000110029,prismNat% 60000000110030,prismNat% 60000000110031,prismNat% 60000000110032,prismNat% 60000000110033,prismNat% 60000000110034,prismNat% 60000000110035,prismNat% 60000000110036,prismNat% 60000000110037,prismNat% 60000000110038,prismNat% 60000000110039,prismNat% 60000000110040,prismNat% 60000000110041,prismNat% 60000000110042,prismNat% 60000000110043,prismNat% 60000000110044,prismNat% 60000000110045,prismNat% 60000000110046,prismNat% 60000000110047,prismNat% 60000000110048,prismNat% 60000000110049,prismNat% 60000000110050,prismNat% 60000000110051]
def pay2_3_26_52 : Int := Stream.word (prismNat% 60002032026052)
theorem stamp2_3_26_52 : Run route2 (trace route2 (zeros core)) core list2_3_26_52 pay2_3_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_26_52
end
end Thomson.Prism.Route.Spin42.After60
