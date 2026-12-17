import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_187_210 : List Nat := [prismNat% 42000000030187,prismNat% 42000000030188,prismNat% 42000000030189,prismNat% 42000000030190,prismNat% 42000000030191,prismNat% 42000000030192,prismNat% 42000000030193,prismNat% 42000000030194,prismNat% 42000000030195,prismNat% 42000000030196,prismNat% 42000000030197,prismNat% 42000000030198,prismNat% 42000000030199,prismNat% 42000000030200,prismNat% 42000000030201,prismNat% 42000000030202,prismNat% 42000000030203,prismNat% 42000000030204,prismNat% 42000000030205,prismNat% 42000000030206,prismNat% 42000000030207,prismNat% 42000000030208,prismNat% 42000000030209]
def mass_1_187_210 : Int := Stream.word (prismNat% 42001031187210)
theorem proved_1_187_210 : Run g1 (trace g1 (zeros base)) base cols_1_187_210 mass_1_187_210 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_187_210
end
end Thomson.Prism.Route.B3.Side42
