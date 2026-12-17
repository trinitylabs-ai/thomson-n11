import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_192_216 : List Nat := [prismNat% 48000000010192,prismNat% 48000000010193,prismNat% 48000000010194,prismNat% 48000000010195,prismNat% 48000000010196,prismNat% 48000000010197,prismNat% 48000000010198,prismNat% 48000000010199,prismNat% 48000000010200,prismNat% 48000000010201,prismNat% 48000000010202,prismNat% 48000000010203,prismNat% 48000000010204,prismNat% 48000000010205,prismNat% 48000000010206,prismNat% 48000000010207,prismNat% 48000000010208,prismNat% 48000000010209,prismNat% 48000000010210,prismNat% 48000000010211,prismNat% 48000000010212,prismNat% 48000000010213,prismNat% 48000000010214,prismNat% 48000000010215]
def mass_2_192_216 : Int := Stream.word (prismNat% 48001012192216)
theorem proved_2_192_216 : Run g2 (trace g2 (zeros base)) base cols_2_192_216 mass_2_192_216 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_192_216
end
end Thomson.Prism.Route.B1.Side48
