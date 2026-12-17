import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_336_360 : List Nat := [prismNat% 64000000020336,prismNat% 64000000020337,prismNat% 64000000020338,prismNat% 64000000020339,prismNat% 64000000020340,prismNat% 64000000020341,prismNat% 64000000020342,prismNat% 64000000020343,prismNat% 64000000020344,prismNat% 64000000020345,prismNat% 64000000020346,prismNat% 64000000020347,prismNat% 64000000020348,prismNat% 64000000020349,prismNat% 64000000020350,prismNat% 64000000020351,prismNat% 64000000020352,prismNat% 64000000020353,prismNat% 64000000020354,prismNat% 64000000020355,prismNat% 64000000020356,prismNat% 64000000020357,prismNat% 64000000020358,prismNat% 64000000020359]
def mass_2_336_360 : Int := Stream.word (prismNat% 64001022336360)
theorem proved_2_336_360 : Run g2 (trace g2 (zeros base)) base cols_2_336_360 mass_2_336_360 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_336_360
end
end Thomson.Prism.Route.B2.Side64
