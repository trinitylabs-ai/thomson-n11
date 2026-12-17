import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_216_240 : List Nat := [prismNat% 60000000020216,prismNat% 60000000020217,prismNat% 60000000020218,prismNat% 60000000020219,prismNat% 60000000020220,prismNat% 60000000020221,prismNat% 60000000020222,prismNat% 60000000020223,prismNat% 60000000020224,prismNat% 60000000020225,prismNat% 60000000020226,prismNat% 60000000020227,prismNat% 60000000020228,prismNat% 60000000020229,prismNat% 60000000020230,prismNat% 60000000020231,prismNat% 60000000020232,prismNat% 60000000020233,prismNat% 60000000020234,prismNat% 60000000020235,prismNat% 60000000020236,prismNat% 60000000020237,prismNat% 60000000020238,prismNat% 60000000020239]
def mass_2_216_240 : Int := Stream.word (prismNat% 60001022216240)
theorem proved_2_216_240 : Run g2 (trace g2 (zeros base)) base cols_2_216_240 mass_2_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_216_240
end
end Thomson.Prism.Route.B2.Side60
