import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After67B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_182_209 : List Nat := [prismNat% 67000000150182,prismNat% 67000000150183,prismNat% 67000000150184,prismNat% 67000000150185,prismNat% 67000000150186,prismNat% 67000000150187,prismNat% 67000000150188,prismNat% 67000000150189,prismNat% 67000000150190,prismNat% 67000000150191,prismNat% 67000000150192,prismNat% 67000000150193,prismNat% 67000000150194,prismNat% 67000000150195,prismNat% 67000000150196,prismNat% 67000000150197,prismNat% 67000000150198,prismNat% 67000000150199,prismNat% 67000000150200,prismNat% 67000000150201,prismNat% 67000000150202,prismNat% 67000000150203,prismNat% 67000000150204,prismNat% 67000000150205,prismNat% 67000000150206,prismNat% 67000000150207,prismNat% 67000000150208]
def pay0_3_182_209 : Int := Stream.word (prismNat% 67003030182209)
theorem stamp0_3_182_209 : Run route0 (trace route0 (zeros core)) core list0_3_182_209 pay0_3_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_182_209
end
end Thomson.Prism.Route.Spin42.After67B
