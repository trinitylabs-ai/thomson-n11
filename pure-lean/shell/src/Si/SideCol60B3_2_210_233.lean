import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_210_233 : List Nat := [prismNat% 60000000030210,prismNat% 60000000030211,prismNat% 60000000030212,prismNat% 60000000030213,prismNat% 60000000030214,prismNat% 60000000030215,prismNat% 60000000030216,prismNat% 60000000030217,prismNat% 60000000030218,prismNat% 60000000030219,prismNat% 60000000030220,prismNat% 60000000030221,prismNat% 60000000030222,prismNat% 60000000030223,prismNat% 60000000030224,prismNat% 60000000030225,prismNat% 60000000030226,prismNat% 60000000030227,prismNat% 60000000030228,prismNat% 60000000030229,prismNat% 60000000030230,prismNat% 60000000030231,prismNat% 60000000030232]
def mass_2_210_233 : Int := Stream.word (prismNat% 60001032210233)
theorem proved_2_210_233 : Run g2 (trace g2 (zeros base)) base cols_2_210_233 mass_2_210_233 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_210_233
end
end Thomson.Prism.Route.B3.Side60
