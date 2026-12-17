import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_163_187 : List Nat := [prismNat% 69000000030163,prismNat% 69000000030164,prismNat% 69000000030165,prismNat% 69000000030166,prismNat% 69000000030167,prismNat% 69000000030168,prismNat% 69000000030169,prismNat% 69000000030170,prismNat% 69000000030171,prismNat% 69000000030172,prismNat% 69000000030173,prismNat% 69000000030174,prismNat% 69000000030175,prismNat% 69000000030176,prismNat% 69000000030177,prismNat% 69000000030178,prismNat% 69000000030179,prismNat% 69000000030180,prismNat% 69000000030181,prismNat% 69000000030182,prismNat% 69000000030183,prismNat% 69000000030184,prismNat% 69000000030185,prismNat% 69000000030186]
def mass_0_163_187 : Int := Stream.word (prismNat% 69001030163187)
theorem proved_0_163_187 : Run g0 (trace g0 (zeros base)) base cols_0_163_187 mass_0_163_187 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_163_187
end
end Thomson.Prism.Route.B3.Side69
