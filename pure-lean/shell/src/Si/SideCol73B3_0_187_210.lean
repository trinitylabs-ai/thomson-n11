import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_187_210 : List Nat := [prismNat% 73000000030187,prismNat% 73000000030188,prismNat% 73000000030189,prismNat% 73000000030190,prismNat% 73000000030191,prismNat% 73000000030192,prismNat% 73000000030193,prismNat% 73000000030194,prismNat% 73000000030195,prismNat% 73000000030196,prismNat% 73000000030197,prismNat% 73000000030198,prismNat% 73000000030199,prismNat% 73000000030200,prismNat% 73000000030201,prismNat% 73000000030202,prismNat% 73000000030203,prismNat% 73000000030204,prismNat% 73000000030205,prismNat% 73000000030206,prismNat% 73000000030207,prismNat% 73000000030208,prismNat% 73000000030209]
def mass_0_187_210 : Int := Stream.word (prismNat% 73001030187210)
theorem proved_0_187_210 : Run g0 (trace g0 (zeros base)) base cols_0_187_210 mass_0_187_210 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_187_210
end
end Thomson.Prism.Route.B3.Side73
