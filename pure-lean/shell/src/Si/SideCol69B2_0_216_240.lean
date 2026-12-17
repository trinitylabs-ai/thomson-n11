import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_216_240 : List Nat := [prismNat% 69000000020216,prismNat% 69000000020217,prismNat% 69000000020218,prismNat% 69000000020219,prismNat% 69000000020220,prismNat% 69000000020221,prismNat% 69000000020222,prismNat% 69000000020223,prismNat% 69000000020224,prismNat% 69000000020225,prismNat% 69000000020226,prismNat% 69000000020227,prismNat% 69000000020228,prismNat% 69000000020229,prismNat% 69000000020230,prismNat% 69000000020231,prismNat% 69000000020232,prismNat% 69000000020233,prismNat% 69000000020234,prismNat% 69000000020235,prismNat% 69000000020236,prismNat% 69000000020237,prismNat% 69000000020238,prismNat% 69000000020239]
def mass_0_216_240 : Int := Stream.word (prismNat% 69001020216240)
theorem proved_0_216_240 : Run g0 (trace g0 (zeros base)) base cols_0_216_240 mass_0_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_216_240
end
end Thomson.Prism.Route.B2.Side69
