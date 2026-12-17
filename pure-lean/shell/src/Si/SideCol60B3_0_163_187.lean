import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_163_187 : List Nat := [prismNat% 60000000030163,prismNat% 60000000030164,prismNat% 60000000030165,prismNat% 60000000030166,prismNat% 60000000030167,prismNat% 60000000030168,prismNat% 60000000030169,prismNat% 60000000030170,prismNat% 60000000030171,prismNat% 60000000030172,prismNat% 60000000030173,prismNat% 60000000030174,prismNat% 60000000030175,prismNat% 60000000030176,prismNat% 60000000030177,prismNat% 60000000030178,prismNat% 60000000030179,prismNat% 60000000030180,prismNat% 60000000030181,prismNat% 60000000030182,prismNat% 60000000030183,prismNat% 60000000030184,prismNat% 60000000030185,prismNat% 60000000030186]
def mass_0_163_187 : Int := Stream.word (prismNat% 60001030163187)
theorem proved_0_163_187 : Run g0 (trace g0 (zeros base)) base cols_0_163_187 mass_0_163_187 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_163_187
end
end Thomson.Prism.Route.B3.Side60
