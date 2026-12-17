import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_168_192 : List Nat := [prismNat% 60000000020168,prismNat% 60000000020169,prismNat% 60000000020170,prismNat% 60000000020171,prismNat% 60000000020172,prismNat% 60000000020173,prismNat% 60000000020174,prismNat% 60000000020175,prismNat% 60000000020176,prismNat% 60000000020177,prismNat% 60000000020178,prismNat% 60000000020179,prismNat% 60000000020180,prismNat% 60000000020181,prismNat% 60000000020182,prismNat% 60000000020183,prismNat% 60000000020184,prismNat% 60000000020185,prismNat% 60000000020186,prismNat% 60000000020187,prismNat% 60000000020188,prismNat% 60000000020189,prismNat% 60000000020190,prismNat% 60000000020191]
def mass_2_168_192 : Int := Stream.word (prismNat% 60001022168192)
theorem proved_2_168_192 : Run g2 (trace g2 (zeros base)) base cols_2_168_192 mass_2_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_168_192
end
end Thomson.Prism.Route.B2.Side60
