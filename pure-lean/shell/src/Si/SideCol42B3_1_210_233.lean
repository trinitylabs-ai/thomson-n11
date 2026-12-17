import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_210_233 : List Nat := [prismNat% 42000000030210,prismNat% 42000000030211,prismNat% 42000000030212,prismNat% 42000000030213,prismNat% 42000000030214,prismNat% 42000000030215,prismNat% 42000000030216,prismNat% 42000000030217,prismNat% 42000000030218,prismNat% 42000000030219,prismNat% 42000000030220,prismNat% 42000000030221,prismNat% 42000000030222,prismNat% 42000000030223,prismNat% 42000000030224,prismNat% 42000000030225,prismNat% 42000000030226,prismNat% 42000000030227,prismNat% 42000000030228,prismNat% 42000000030229,prismNat% 42000000030230,prismNat% 42000000030231,prismNat% 42000000030232]
def mass_1_210_233 : Int := Stream.word (prismNat% 42001031210233)
theorem proved_1_210_233 : Run g1 (trace g1 (zeros base)) base cols_1_210_233 mass_1_210_233 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_210_233
end
end Thomson.Prism.Route.B3.Side42
