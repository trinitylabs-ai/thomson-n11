import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_192_216 : List Nat := [prismNat% 42000000010192,prismNat% 42000000010193,prismNat% 42000000010194,prismNat% 42000000010195,prismNat% 42000000010196,prismNat% 42000000010197,prismNat% 42000000010198,prismNat% 42000000010199,prismNat% 42000000010200,prismNat% 42000000010201,prismNat% 42000000010202,prismNat% 42000000010203,prismNat% 42000000010204,prismNat% 42000000010205,prismNat% 42000000010206,prismNat% 42000000010207,prismNat% 42000000010208,prismNat% 42000000010209,prismNat% 42000000010210,prismNat% 42000000010211,prismNat% 42000000010212,prismNat% 42000000010213,prismNat% 42000000010214,prismNat% 42000000010215]
def mass_0_192_216 : Int := Stream.word (prismNat% 42001010192216)
theorem proved_0_192_216 : Run g0 (trace g0 (zeros base)) base cols_0_192_216 mass_0_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_192_216
end
end Thomson.Prism.Route.B1.Side42
