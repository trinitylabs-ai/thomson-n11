import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_168_192 : List Nat := [prismNat% 64000000020168,prismNat% 64000000020169,prismNat% 64000000020170,prismNat% 64000000020171,prismNat% 64000000020172,prismNat% 64000000020173,prismNat% 64000000020174,prismNat% 64000000020175,prismNat% 64000000020176,prismNat% 64000000020177,prismNat% 64000000020178,prismNat% 64000000020179,prismNat% 64000000020180,prismNat% 64000000020181,prismNat% 64000000020182,prismNat% 64000000020183,prismNat% 64000000020184,prismNat% 64000000020185,prismNat% 64000000020186,prismNat% 64000000020187,prismNat% 64000000020188,prismNat% 64000000020189,prismNat% 64000000020190,prismNat% 64000000020191]
def mass_1_168_192 : Int := Stream.word (prismNat% 64001021168192)
theorem proved_1_168_192 : Run g1 (trace g1 (zeros base)) base cols_1_168_192 mass_1_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_168_192
end
end Thomson.Prism.Route.B2.Side64
