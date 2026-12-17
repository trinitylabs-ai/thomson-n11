import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_192_216 : List Nat := [prismNat% 64000000020192,prismNat% 64000000020193,prismNat% 64000000020194,prismNat% 64000000020195,prismNat% 64000000020196,prismNat% 64000000020197,prismNat% 64000000020198,prismNat% 64000000020199,prismNat% 64000000020200,prismNat% 64000000020201,prismNat% 64000000020202,prismNat% 64000000020203,prismNat% 64000000020204,prismNat% 64000000020205,prismNat% 64000000020206,prismNat% 64000000020207,prismNat% 64000000020208,prismNat% 64000000020209,prismNat% 64000000020210,prismNat% 64000000020211,prismNat% 64000000020212,prismNat% 64000000020213,prismNat% 64000000020214,prismNat% 64000000020215]
def mass_1_192_216 : Int := Stream.word (prismNat% 64001021192216)
theorem proved_1_192_216 : Run g1 (trace g1 (zeros base)) base cols_1_192_216 mass_1_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_192_216
end
end Thomson.Prism.Route.B2.Side64
