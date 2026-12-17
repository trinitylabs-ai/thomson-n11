import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_336_360 : List Nat := [prismNat% 42000000010336,prismNat% 42000000010337,prismNat% 42000000010338,prismNat% 42000000010339,prismNat% 42000000010340,prismNat% 42000000010341,prismNat% 42000000010342,prismNat% 42000000010343,prismNat% 42000000010344,prismNat% 42000000010345,prismNat% 42000000010346,prismNat% 42000000010347,prismNat% 42000000010348,prismNat% 42000000010349,prismNat% 42000000010350,prismNat% 42000000010351,prismNat% 42000000010352,prismNat% 42000000010353,prismNat% 42000000010354,prismNat% 42000000010355,prismNat% 42000000010356,prismNat% 42000000010357,prismNat% 42000000010358,prismNat% 42000000010359]
def mass_1_336_360 : Int := Stream.word (prismNat% 42001011336360)
theorem proved_1_336_360 : Run g1 (trace g1 (zeros base)) base cols_1_336_360 mass_1_336_360 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_336_360
end
end Thomson.Prism.Route.B1.Side42
