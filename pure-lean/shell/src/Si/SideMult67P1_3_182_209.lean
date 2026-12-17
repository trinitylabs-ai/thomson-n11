import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list1_3_182_209 : List Nat := [prismNat% 67000000110182,prismNat% 67000000110183,prismNat% 67000000110184,prismNat% 67000000110185,prismNat% 67000000110186,prismNat% 67000000110187,prismNat% 67000000110188,prismNat% 67000000110189,prismNat% 67000000110190,prismNat% 67000000110191,prismNat% 67000000110192,prismNat% 67000000110193,prismNat% 67000000110194,prismNat% 67000000110195,prismNat% 67000000110196,prismNat% 67000000110197,prismNat% 67000000110198,prismNat% 67000000110199,prismNat% 67000000110200,prismNat% 67000000110201,prismNat% 67000000110202,prismNat% 67000000110203,prismNat% 67000000110204,prismNat% 67000000110205,prismNat% 67000000110206,prismNat% 67000000110207,prismNat% 67000000110208]
def pay1_3_182_209 : Int := Stream.word (prismNat% 67002031182209)
theorem stamp1_3_182_209 : Run route1 (trace route1 (zeros core)) core list1_3_182_209 pay1_3_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp1_3_182_209
end
end Thomson.Prism.Route.Spin42.After67
