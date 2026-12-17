import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_1_104_130 : List Nat := [prismNat% 67000000130104,prismNat% 67000000130105,prismNat% 67000000130106,prismNat% 67000000130107,prismNat% 67000000130108,prismNat% 67000000130109,prismNat% 67000000130110,prismNat% 67000000130111,prismNat% 67000000130112,prismNat% 67000000130113,prismNat% 67000000130114,prismNat% 67000000130115,prismNat% 67000000130116,prismNat% 67000000130117,prismNat% 67000000130118,prismNat% 67000000130119,prismNat% 67000000130120,prismNat% 67000000130121,prismNat% 67000000130122,prismNat% 67000000130123,prismNat% 67000000130124,prismNat% 67000000130125,prismNat% 67000000130126,prismNat% 67000000130127,prismNat% 67000000130128,prismNat% 67000000130129]
def pay2_1_104_130 : Int := Stream.word (prismNat% 67003012104130)
theorem stamp2_1_104_130 : Run route2 (trace route2 (zeros core)) core list2_1_104_130 pay2_1_104_130 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_1_104_130
end
end Thomson.Prism.Route.Spin42.After67B
