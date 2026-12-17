import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_163_187 : List Nat := [prismNat% 42000000030163,prismNat% 42000000030164,prismNat% 42000000030165,prismNat% 42000000030166,prismNat% 42000000030167,prismNat% 42000000030168,prismNat% 42000000030169,prismNat% 42000000030170,prismNat% 42000000030171,prismNat% 42000000030172,prismNat% 42000000030173,prismNat% 42000000030174,prismNat% 42000000030175,prismNat% 42000000030176,prismNat% 42000000030177,prismNat% 42000000030178,prismNat% 42000000030179,prismNat% 42000000030180,prismNat% 42000000030181,prismNat% 42000000030182,prismNat% 42000000030183,prismNat% 42000000030184,prismNat% 42000000030185,prismNat% 42000000030186]
def mass_2_163_187 : Int := Stream.word (prismNat% 42001032163187)
theorem proved_2_163_187 : Run g2 (trace g2 (zeros base)) base cols_2_163_187 mass_2_163_187 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_163_187
end
end Thomson.Prism.Route.B3.Side42
