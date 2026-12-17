import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_210_233 : List Nat := [prismNat% 69000000030210,prismNat% 69000000030211,prismNat% 69000000030212,prismNat% 69000000030213,prismNat% 69000000030214,prismNat% 69000000030215,prismNat% 69000000030216,prismNat% 69000000030217,prismNat% 69000000030218,prismNat% 69000000030219,prismNat% 69000000030220,prismNat% 69000000030221,prismNat% 69000000030222,prismNat% 69000000030223,prismNat% 69000000030224,prismNat% 69000000030225,prismNat% 69000000030226,prismNat% 69000000030227,prismNat% 69000000030228,prismNat% 69000000030229,prismNat% 69000000030230,prismNat% 69000000030231,prismNat% 69000000030232]
def mass_0_210_233 : Int := Stream.word (prismNat% 69001030210233)
theorem proved_0_210_233 : Run g0 (trace g0 (zeros base)) base cols_0_210_233 mass_0_210_233 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_210_233
end
end Thomson.Prism.Route.B3.Side69
