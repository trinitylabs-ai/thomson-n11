import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_163_187 : List Nat := [prismNat% 73000000030163,prismNat% 73000000030164,prismNat% 73000000030165,prismNat% 73000000030166,prismNat% 73000000030167,prismNat% 73000000030168,prismNat% 73000000030169,prismNat% 73000000030170,prismNat% 73000000030171,prismNat% 73000000030172,prismNat% 73000000030173,prismNat% 73000000030174,prismNat% 73000000030175,prismNat% 73000000030176,prismNat% 73000000030177,prismNat% 73000000030178,prismNat% 73000000030179,prismNat% 73000000030180,prismNat% 73000000030181,prismNat% 73000000030182,prismNat% 73000000030183,prismNat% 73000000030184,prismNat% 73000000030185,prismNat% 73000000030186]
def mass_1_163_187 : Int := Stream.word (prismNat% 73001031163187)
theorem proved_1_163_187 : Run g1 (trace g1 (zeros base)) base cols_1_163_187 mass_1_163_187 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_163_187
end
end Thomson.Prism.Route.B3.Side73
