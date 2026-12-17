import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_168_192 : List Nat := [prismNat% 42000000020168,prismNat% 42000000020169,prismNat% 42000000020170,prismNat% 42000000020171,prismNat% 42000000020172,prismNat% 42000000020173,prismNat% 42000000020174,prismNat% 42000000020175,prismNat% 42000000020176,prismNat% 42000000020177,prismNat% 42000000020178,prismNat% 42000000020179,prismNat% 42000000020180,prismNat% 42000000020181,prismNat% 42000000020182,prismNat% 42000000020183,prismNat% 42000000020184,prismNat% 42000000020185,prismNat% 42000000020186,prismNat% 42000000020187,prismNat% 42000000020188,prismNat% 42000000020189,prismNat% 42000000020190,prismNat% 42000000020191]
def mass_1_168_192 : Int := Stream.word (prismNat% 42001021168192)
theorem proved_1_168_192 : Run g1 (trace g1 (zeros base)) base cols_1_168_192 mass_1_168_192 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_168_192
end
end Thomson.Prism.Route.B2.Side42
