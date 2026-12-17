import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_192_216 : List Nat := [prismNat% 60000000010192,prismNat% 60000000010193,prismNat% 60000000010194,prismNat% 60000000010195,prismNat% 60000000010196,prismNat% 60000000010197,prismNat% 60000000010198,prismNat% 60000000010199,prismNat% 60000000010200,prismNat% 60000000010201,prismNat% 60000000010202,prismNat% 60000000010203,prismNat% 60000000010204,prismNat% 60000000010205,prismNat% 60000000010206,prismNat% 60000000010207,prismNat% 60000000010208,prismNat% 60000000010209,prismNat% 60000000010210,prismNat% 60000000010211,prismNat% 60000000010212,prismNat% 60000000010213,prismNat% 60000000010214,prismNat% 60000000010215]
def mass_2_192_216 : Int := Stream.word (prismNat% 60001012192216)
theorem proved_2_192_216 : Run g2 (trace g2 (zeros base)) base cols_2_192_216 mass_2_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_192_216
end
end Thomson.Prism.Route.B1.Side60
