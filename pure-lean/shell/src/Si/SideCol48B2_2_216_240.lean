import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_216_240 : List Nat := [prismNat% 48000000020216,prismNat% 48000000020217,prismNat% 48000000020218,prismNat% 48000000020219,prismNat% 48000000020220,prismNat% 48000000020221,prismNat% 48000000020222,prismNat% 48000000020223,prismNat% 48000000020224,prismNat% 48000000020225,prismNat% 48000000020226,prismNat% 48000000020227,prismNat% 48000000020228,prismNat% 48000000020229,prismNat% 48000000020230,prismNat% 48000000020231,prismNat% 48000000020232,prismNat% 48000000020233,prismNat% 48000000020234,prismNat% 48000000020235,prismNat% 48000000020236,prismNat% 48000000020237,prismNat% 48000000020238,prismNat% 48000000020239]
def mass_2_216_240 : Int := Stream.word (prismNat% 48001022216240)
theorem proved_2_216_240 : Run g2 (trace g2 (zeros base)) base cols_2_216_240 mass_2_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_216_240
end
end Thomson.Prism.Route.B2.Side48
