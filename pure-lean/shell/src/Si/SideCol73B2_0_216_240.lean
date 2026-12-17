import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_216_240 : List Nat := [prismNat% 73000000020216,prismNat% 73000000020217,prismNat% 73000000020218,prismNat% 73000000020219,prismNat% 73000000020220,prismNat% 73000000020221,prismNat% 73000000020222,prismNat% 73000000020223,prismNat% 73000000020224,prismNat% 73000000020225,prismNat% 73000000020226,prismNat% 73000000020227,prismNat% 73000000020228,prismNat% 73000000020229,prismNat% 73000000020230,prismNat% 73000000020231,prismNat% 73000000020232,prismNat% 73000000020233,prismNat% 73000000020234,prismNat% 73000000020235,prismNat% 73000000020236,prismNat% 73000000020237,prismNat% 73000000020238,prismNat% 73000000020239]
def mass_0_216_240 : Int := Stream.word (prismNat% 73001020216240)
theorem proved_0_216_240 : Run g0 (trace g0 (zeros base)) base cols_0_216_240 mass_0_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_216_240
end
end Thomson.Prism.Route.B2.Side73
