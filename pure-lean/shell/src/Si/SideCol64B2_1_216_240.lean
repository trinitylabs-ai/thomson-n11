import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_216_240 : List Nat := [prismNat% 64000000020216,prismNat% 64000000020217,prismNat% 64000000020218,prismNat% 64000000020219,prismNat% 64000000020220,prismNat% 64000000020221,prismNat% 64000000020222,prismNat% 64000000020223,prismNat% 64000000020224,prismNat% 64000000020225,prismNat% 64000000020226,prismNat% 64000000020227,prismNat% 64000000020228,prismNat% 64000000020229,prismNat% 64000000020230,prismNat% 64000000020231,prismNat% 64000000020232,prismNat% 64000000020233,prismNat% 64000000020234,prismNat% 64000000020235,prismNat% 64000000020236,prismNat% 64000000020237,prismNat% 64000000020238,prismNat% 64000000020239]
def mass_1_216_240 : Int := Stream.word (prismNat% 64001021216240)
theorem proved_1_216_240 : Run g1 (trace g1 (zeros base)) base cols_1_216_240 mass_1_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_216_240
end
end Thomson.Prism.Route.B2.Side64
