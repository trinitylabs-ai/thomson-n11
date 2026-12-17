import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_216_240 : List Nat := [prismNat% 67000000020216,prismNat% 67000000020217,prismNat% 67000000020218,prismNat% 67000000020219,prismNat% 67000000020220,prismNat% 67000000020221,prismNat% 67000000020222,prismNat% 67000000020223,prismNat% 67000000020224,prismNat% 67000000020225,prismNat% 67000000020226,prismNat% 67000000020227,prismNat% 67000000020228,prismNat% 67000000020229,prismNat% 67000000020230,prismNat% 67000000020231,prismNat% 67000000020232,prismNat% 67000000020233,prismNat% 67000000020234,prismNat% 67000000020235,prismNat% 67000000020236,prismNat% 67000000020237,prismNat% 67000000020238,prismNat% 67000000020239]
def mass_1_216_240 : Int := Stream.word (prismNat% 67001021216240)
theorem proved_1_216_240 : Run g1 (trace g1 (zeros base)) base cols_1_216_240 mass_1_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_216_240
end
end Thomson.Prism.Route.B2.Side67
