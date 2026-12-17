import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_336_360 : List Nat := [prismNat% 67000000020336,prismNat% 67000000020337,prismNat% 67000000020338,prismNat% 67000000020339,prismNat% 67000000020340,prismNat% 67000000020341,prismNat% 67000000020342,prismNat% 67000000020343,prismNat% 67000000020344,prismNat% 67000000020345,prismNat% 67000000020346,prismNat% 67000000020347,prismNat% 67000000020348,prismNat% 67000000020349,prismNat% 67000000020350,prismNat% 67000000020351,prismNat% 67000000020352,prismNat% 67000000020353,prismNat% 67000000020354,prismNat% 67000000020355,prismNat% 67000000020356,prismNat% 67000000020357,prismNat% 67000000020358,prismNat% 67000000020359]
def mass_0_336_360 : Int := Stream.word (prismNat% 67001020336360)
theorem proved_0_336_360 : Run g0 (trace g0 (zeros base)) base cols_0_336_360 mass_0_336_360 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_336_360
end
end Thomson.Prism.Route.B2.Side67
