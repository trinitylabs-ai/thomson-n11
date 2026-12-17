import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_336_360 : List Nat := [prismNat% 48000000020336,prismNat% 48000000020337,prismNat% 48000000020338,prismNat% 48000000020339,prismNat% 48000000020340,prismNat% 48000000020341,prismNat% 48000000020342,prismNat% 48000000020343,prismNat% 48000000020344,prismNat% 48000000020345,prismNat% 48000000020346,prismNat% 48000000020347,prismNat% 48000000020348,prismNat% 48000000020349,prismNat% 48000000020350,prismNat% 48000000020351,prismNat% 48000000020352,prismNat% 48000000020353,prismNat% 48000000020354,prismNat% 48000000020355,prismNat% 48000000020356,prismNat% 48000000020357,prismNat% 48000000020358,prismNat% 48000000020359]
def mass_1_336_360 : Int := Stream.word (prismNat% 48001021336360)
theorem proved_1_336_360 : Run g1 (trace g1 (zeros base)) base cols_1_336_360 mass_1_336_360 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_336_360
end
end Thomson.Prism.Route.B2.Side48
