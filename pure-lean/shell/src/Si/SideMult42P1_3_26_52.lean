import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_26_52 : List Nat := [prismNat% 42000000110026,prismNat% 42000000110027,prismNat% 42000000110028,prismNat% 42000000110029,prismNat% 42000000110030,prismNat% 42000000110031,prismNat% 42000000110032,prismNat% 42000000110033,prismNat% 42000000110034,prismNat% 42000000110035,prismNat% 42000000110036,prismNat% 42000000110037,prismNat% 42000000110038,prismNat% 42000000110039,prismNat% 42000000110040,prismNat% 42000000110041,prismNat% 42000000110042,prismNat% 42000000110043,prismNat% 42000000110044,prismNat% 42000000110045,prismNat% 42000000110046,prismNat% 42000000110047,prismNat% 42000000110048,prismNat% 42000000110049,prismNat% 42000000110050,prismNat% 42000000110051]
def pay1_3_26_52 : Int := Stream.word (prismNat% 42002031026052)
theorem stamp1_3_26_52 : Run route1 (trace route1 (zeros core)) core list1_3_26_52 pay1_3_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_26_52
end
end Thomson.Prism.Route.Spin42
