import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_192_216 : List Nat := [prismNat% 67000000010192,prismNat% 67000000010193,prismNat% 67000000010194,prismNat% 67000000010195,prismNat% 67000000010196,prismNat% 67000000010197,prismNat% 67000000010198,prismNat% 67000000010199,prismNat% 67000000010200,prismNat% 67000000010201,prismNat% 67000000010202,prismNat% 67000000010203,prismNat% 67000000010204,prismNat% 67000000010205,prismNat% 67000000010206,prismNat% 67000000010207,prismNat% 67000000010208,prismNat% 67000000010209,prismNat% 67000000010210,prismNat% 67000000010211,prismNat% 67000000010212,prismNat% 67000000010213,prismNat% 67000000010214,prismNat% 67000000010215]
def mass_1_192_216 : Int := Stream.word (prismNat% 67001011192216)
theorem proved_1_192_216 : Run g1 (trace g1 (zeros base)) base cols_1_192_216 mass_1_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_192_216
end
end Thomson.Prism.Route.B1.Side67
