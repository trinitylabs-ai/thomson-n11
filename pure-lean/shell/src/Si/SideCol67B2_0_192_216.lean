import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_192_216 : List Nat := [prismNat% 67000000020192,prismNat% 67000000020193,prismNat% 67000000020194,prismNat% 67000000020195,prismNat% 67000000020196,prismNat% 67000000020197,prismNat% 67000000020198,prismNat% 67000000020199,prismNat% 67000000020200,prismNat% 67000000020201,prismNat% 67000000020202,prismNat% 67000000020203,prismNat% 67000000020204,prismNat% 67000000020205,prismNat% 67000000020206,prismNat% 67000000020207,prismNat% 67000000020208,prismNat% 67000000020209,prismNat% 67000000020210,prismNat% 67000000020211,prismNat% 67000000020212,prismNat% 67000000020213,prismNat% 67000000020214,prismNat% 67000000020215]
def mass_0_192_216 : Int := Stream.word (prismNat% 67001020192216)
theorem proved_0_192_216 : Run g0 (trace g0 (zeros base)) base cols_0_192_216 mass_0_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_192_216
end
end Thomson.Prism.Route.B2.Side67
