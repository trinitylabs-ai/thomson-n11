import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_192_216 : List Nat := [prismNat% 73000000020192,prismNat% 73000000020193,prismNat% 73000000020194,prismNat% 73000000020195,prismNat% 73000000020196,prismNat% 73000000020197,prismNat% 73000000020198,prismNat% 73000000020199,prismNat% 73000000020200,prismNat% 73000000020201,prismNat% 73000000020202,prismNat% 73000000020203,prismNat% 73000000020204,prismNat% 73000000020205,prismNat% 73000000020206,prismNat% 73000000020207,prismNat% 73000000020208,prismNat% 73000000020209,prismNat% 73000000020210,prismNat% 73000000020211,prismNat% 73000000020212,prismNat% 73000000020213,prismNat% 73000000020214,prismNat% 73000000020215]
def mass_2_192_216 : Int := Stream.word (prismNat% 73001022192216)
theorem proved_2_192_216 : Run g2 (trace g2 (zeros base)) base cols_2_192_216 mass_2_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_192_216
end
end Thomson.Prism.Route.B2.Side73
