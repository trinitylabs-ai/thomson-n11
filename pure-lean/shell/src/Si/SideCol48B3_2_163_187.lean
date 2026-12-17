import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_163_187 : List Nat := [prismNat% 48000000030163,prismNat% 48000000030164,prismNat% 48000000030165,prismNat% 48000000030166,prismNat% 48000000030167,prismNat% 48000000030168,prismNat% 48000000030169,prismNat% 48000000030170,prismNat% 48000000030171,prismNat% 48000000030172,prismNat% 48000000030173,prismNat% 48000000030174,prismNat% 48000000030175,prismNat% 48000000030176,prismNat% 48000000030177,prismNat% 48000000030178,prismNat% 48000000030179,prismNat% 48000000030180,prismNat% 48000000030181,prismNat% 48000000030182,prismNat% 48000000030183,prismNat% 48000000030184,prismNat% 48000000030185,prismNat% 48000000030186]
def mass_2_163_187 : Int := Stream.word (prismNat% 48001032163187)
theorem proved_2_163_187 : Run g2 (trace g2 (zeros base)) base cols_2_163_187 mass_2_163_187 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_163_187
end
end Thomson.Prism.Route.B3.Side48
