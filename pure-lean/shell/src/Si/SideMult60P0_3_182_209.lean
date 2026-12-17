import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After60
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_182_209 : List Nat := [prismNat% 60000000110182,prismNat% 60000000110183,prismNat% 60000000110184,prismNat% 60000000110185,prismNat% 60000000110186,prismNat% 60000000110187,prismNat% 60000000110188,prismNat% 60000000110189,prismNat% 60000000110190,prismNat% 60000000110191,prismNat% 60000000110192,prismNat% 60000000110193,prismNat% 60000000110194,prismNat% 60000000110195,prismNat% 60000000110196,prismNat% 60000000110197,prismNat% 60000000110198,prismNat% 60000000110199,prismNat% 60000000110200,prismNat% 60000000110201,prismNat% 60000000110202,prismNat% 60000000110203,prismNat% 60000000110204,prismNat% 60000000110205,prismNat% 60000000110206,prismNat% 60000000110207,prismNat% 60000000110208]
def pay0_3_182_209 : Int := Stream.word (prismNat% 60002030182209)
theorem stamp0_3_182_209 : Run route0 (trace route0 (zeros core)) core list0_3_182_209 pay0_3_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_182_209
end
end Thomson.Prism.Route.Spin42.After60
