import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_192_216 : List Nat := [prismNat% 73000000010192,prismNat% 73000000010193,prismNat% 73000000010194,prismNat% 73000000010195,prismNat% 73000000010196,prismNat% 73000000010197,prismNat% 73000000010198,prismNat% 73000000010199,prismNat% 73000000010200,prismNat% 73000000010201,prismNat% 73000000010202,prismNat% 73000000010203,prismNat% 73000000010204,prismNat% 73000000010205,prismNat% 73000000010206,prismNat% 73000000010207,prismNat% 73000000010208,prismNat% 73000000010209,prismNat% 73000000010210,prismNat% 73000000010211,prismNat% 73000000010212,prismNat% 73000000010213,prismNat% 73000000010214,prismNat% 73000000010215]
def mass_1_192_216 : Int := Stream.word (prismNat% 73001011192216)
theorem proved_1_192_216 : Run g1 (trace g1 (zeros base)) base cols_1_192_216 mass_1_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_192_216
end
end Thomson.Prism.Route.B1.Side73
