import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_192_216 : List Nat := [prismNat% 60000000020192,prismNat% 60000000020193,prismNat% 60000000020194,prismNat% 60000000020195,prismNat% 60000000020196,prismNat% 60000000020197,prismNat% 60000000020198,prismNat% 60000000020199,prismNat% 60000000020200,prismNat% 60000000020201,prismNat% 60000000020202,prismNat% 60000000020203,prismNat% 60000000020204,prismNat% 60000000020205,prismNat% 60000000020206,prismNat% 60000000020207,prismNat% 60000000020208,prismNat% 60000000020209,prismNat% 60000000020210,prismNat% 60000000020211,prismNat% 60000000020212,prismNat% 60000000020213,prismNat% 60000000020214,prismNat% 60000000020215]
def mass_2_192_216 : Int := Stream.word (prismNat% 60001022192216)
theorem proved_2_192_216 : Run g2 (trace g2 (zeros base)) base cols_2_192_216 mass_2_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_192_216
end
end Thomson.Prism.Route.B2.Side60
