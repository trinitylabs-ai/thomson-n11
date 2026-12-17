import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After64
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list2_3_182_209 : List Nat := [prismNat% 64000000110182,prismNat% 64000000110183,prismNat% 64000000110184,prismNat% 64000000110185,prismNat% 64000000110186,prismNat% 64000000110187,prismNat% 64000000110188,prismNat% 64000000110189,prismNat% 64000000110190,prismNat% 64000000110191,prismNat% 64000000110192,prismNat% 64000000110193,prismNat% 64000000110194,prismNat% 64000000110195,prismNat% 64000000110196,prismNat% 64000000110197,prismNat% 64000000110198,prismNat% 64000000110199,prismNat% 64000000110200,prismNat% 64000000110201,prismNat% 64000000110202,prismNat% 64000000110203,prismNat% 64000000110204,prismNat% 64000000110205,prismNat% 64000000110206,prismNat% 64000000110207,prismNat% 64000000110208]
def pay2_3_182_209 : Int := Stream.word (prismNat% 64002032182209)
theorem stamp2_3_182_209 : Run route2 (trace route2 (zeros core)) core list2_3_182_209 pay2_3_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp2_3_182_209
end
end Thomson.Prism.Route.Spin42.After64
