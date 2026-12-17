import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_210_233 : List Nat := [prismNat% 73000000030210,prismNat% 73000000030211,prismNat% 73000000030212,prismNat% 73000000030213,prismNat% 73000000030214,prismNat% 73000000030215,prismNat% 73000000030216,prismNat% 73000000030217,prismNat% 73000000030218,prismNat% 73000000030219,prismNat% 73000000030220,prismNat% 73000000030221,prismNat% 73000000030222,prismNat% 73000000030223,prismNat% 73000000030224,prismNat% 73000000030225,prismNat% 73000000030226,prismNat% 73000000030227,prismNat% 73000000030228,prismNat% 73000000030229,prismNat% 73000000030230,prismNat% 73000000030231,prismNat% 73000000030232]
def mass_2_210_233 : Int := Stream.word (prismNat% 73001032210233)
theorem proved_2_210_233 : Run g2 (trace g2 (zeros base)) base cols_2_210_233 mass_2_210_233 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_210_233
end
end Thomson.Prism.Route.B3.Side73
