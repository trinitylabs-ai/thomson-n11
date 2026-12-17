import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_336_360 : List Nat := [prismNat% 60000000010336,prismNat% 60000000010337,prismNat% 60000000010338,prismNat% 60000000010339,prismNat% 60000000010340,prismNat% 60000000010341,prismNat% 60000000010342,prismNat% 60000000010343,prismNat% 60000000010344,prismNat% 60000000010345,prismNat% 60000000010346,prismNat% 60000000010347,prismNat% 60000000010348,prismNat% 60000000010349,prismNat% 60000000010350,prismNat% 60000000010351,prismNat% 60000000010352,prismNat% 60000000010353,prismNat% 60000000010354,prismNat% 60000000010355,prismNat% 60000000010356,prismNat% 60000000010357,prismNat% 60000000010358,prismNat% 60000000010359]
def mass_2_336_360 : Int := Stream.word (prismNat% 60001012336360)
theorem proved_2_336_360 : Run g2 (trace g2 (zeros base)) base cols_2_336_360 mass_2_336_360 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_336_360
end
end Thomson.Prism.Route.B1.Side60
