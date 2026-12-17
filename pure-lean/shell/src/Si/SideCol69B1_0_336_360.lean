import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_336_360 : List Nat := [prismNat% 69000000010336,prismNat% 69000000010337,prismNat% 69000000010338,prismNat% 69000000010339,prismNat% 69000000010340,prismNat% 69000000010341,prismNat% 69000000010342,prismNat% 69000000010343,prismNat% 69000000010344,prismNat% 69000000010345,prismNat% 69000000010346,prismNat% 69000000010347,prismNat% 69000000010348,prismNat% 69000000010349,prismNat% 69000000010350,prismNat% 69000000010351,prismNat% 69000000010352,prismNat% 69000000010353,prismNat% 69000000010354,prismNat% 69000000010355,prismNat% 69000000010356,prismNat% 69000000010357,prismNat% 69000000010358,prismNat% 69000000010359]
def mass_0_336_360 : Int := Stream.word (prismNat% 69001010336360)
theorem proved_0_336_360 : Run g0 (trace g0 (zeros base)) base cols_0_336_360 mass_0_336_360 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_336_360
end
end Thomson.Prism.Route.B1.Side69
