import SideSpinMap42
import PrismNarrow
namespace Thomson.Prism.Route.Spin42.After73B
noncomputable section
set_option maxRecDepth 11000
set_option maxHeartbeats 8900000
def list0_3_182_209 : List Nat := [prismNat% 73000000150182,prismNat% 73000000150183,prismNat% 73000000150184,prismNat% 73000000150185,prismNat% 73000000150186,prismNat% 73000000150187,prismNat% 73000000150188,prismNat% 73000000150189,prismNat% 73000000150190,prismNat% 73000000150191,prismNat% 73000000150192,prismNat% 73000000150193,prismNat% 73000000150194,prismNat% 73000000150195,prismNat% 73000000150196,prismNat% 73000000150197,prismNat% 73000000150198,prismNat% 73000000150199,prismNat% 73000000150200,prismNat% 73000000150201,prismNat% 73000000150202,prismNat% 73000000150203,prismNat% 73000000150204,prismNat% 73000000150205,prismNat% 73000000150206,prismNat% 73000000150207,prismNat% 73000000150208]
def pay0_3_182_209 : Int := Stream.word (prismNat% 73003030182209)
theorem stamp0_3_182_209 : Run route0 (trace route0 (zeros core)) core list0_3_182_209 pay0_3_182_209 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms stamp0_3_182_209
end
end Thomson.Prism.Route.Spin42.After73B
