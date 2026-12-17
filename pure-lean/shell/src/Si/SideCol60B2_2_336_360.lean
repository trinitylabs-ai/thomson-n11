import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_336_360 : List Nat := [prismNat% 60000000020336,prismNat% 60000000020337,prismNat% 60000000020338,prismNat% 60000000020339,prismNat% 60000000020340,prismNat% 60000000020341,prismNat% 60000000020342,prismNat% 60000000020343,prismNat% 60000000020344,prismNat% 60000000020345,prismNat% 60000000020346,prismNat% 60000000020347,prismNat% 60000000020348,prismNat% 60000000020349,prismNat% 60000000020350,prismNat% 60000000020351,prismNat% 60000000020352,prismNat% 60000000020353,prismNat% 60000000020354,prismNat% 60000000020355,prismNat% 60000000020356,prismNat% 60000000020357,prismNat% 60000000020358,prismNat% 60000000020359]
def mass_2_336_360 : Int := Stream.word (prismNat% 60001022336360)
theorem proved_2_336_360 : Run g2 (trace g2 (zeros base)) base cols_2_336_360 mass_2_336_360 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_336_360
end
end Thomson.Prism.Route.B2.Side60
