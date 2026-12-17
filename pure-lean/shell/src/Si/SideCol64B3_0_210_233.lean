import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_210_233 : List Nat := [prismNat% 64000000030210,prismNat% 64000000030211,prismNat% 64000000030212,prismNat% 64000000030213,prismNat% 64000000030214,prismNat% 64000000030215,prismNat% 64000000030216,prismNat% 64000000030217,prismNat% 64000000030218,prismNat% 64000000030219,prismNat% 64000000030220,prismNat% 64000000030221,prismNat% 64000000030222,prismNat% 64000000030223,prismNat% 64000000030224,prismNat% 64000000030225,prismNat% 64000000030226,prismNat% 64000000030227,prismNat% 64000000030228,prismNat% 64000000030229,prismNat% 64000000030230,prismNat% 64000000030231,prismNat% 64000000030232]
def mass_0_210_233 : Int := Stream.word (prismNat% 64001030210233)
theorem proved_0_210_233 : Run g0 (trace g0 (zeros base)) base cols_0_210_233 mass_0_210_233 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_210_233
end
end Thomson.Prism.Route.B3.Side64
