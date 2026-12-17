import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_26_52 : List Nat := [prismNat% 67000000110026,prismNat% 67000000110027,prismNat% 67000000110028,prismNat% 67000000110029,prismNat% 67000000110030,prismNat% 67000000110031,prismNat% 67000000110032,prismNat% 67000000110033,prismNat% 67000000110034,prismNat% 67000000110035,prismNat% 67000000110036,prismNat% 67000000110037,prismNat% 67000000110038,prismNat% 67000000110039,prismNat% 67000000110040,prismNat% 67000000110041,prismNat% 67000000110042,prismNat% 67000000110043,prismNat% 67000000110044,prismNat% 67000000110045,prismNat% 67000000110046,prismNat% 67000000110047,prismNat% 67000000110048,prismNat% 67000000110049,prismNat% 67000000110050,prismNat% 67000000110051]
def pay0_3_26_52 : Int := Stream.word (prismNat% 67002030026052)
theorem stamp0_3_26_52 : Run route0 (trace route0 (zeros core)) core list0_3_26_52 pay0_3_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_26_52
end
end Thomson.Prism.Route.Spin42.After67
