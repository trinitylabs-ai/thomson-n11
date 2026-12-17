import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_26_52 : List Nat := [prismNat% 67000000150026,prismNat% 67000000150027,prismNat% 67000000150028,prismNat% 67000000150029,prismNat% 67000000150030,prismNat% 67000000150031,prismNat% 67000000150032,prismNat% 67000000150033,prismNat% 67000000150034,prismNat% 67000000150035,prismNat% 67000000150036,prismNat% 67000000150037,prismNat% 67000000150038,prismNat% 67000000150039,prismNat% 67000000150040,prismNat% 67000000150041,prismNat% 67000000150042,prismNat% 67000000150043,prismNat% 67000000150044,prismNat% 67000000150045,prismNat% 67000000150046,prismNat% 67000000150047,prismNat% 67000000150048,prismNat% 67000000150049,prismNat% 67000000150050,prismNat% 67000000150051]
def pay1_3_26_52 : Int := Stream.word (prismNat% 67003031026052)
theorem stamp1_3_26_52 : Run route1 (trace route1 (zeros core)) core list1_3_26_52 pay1_3_26_52 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_26_52
end
end Thomson.Prism.Route.Spin42.After67B
