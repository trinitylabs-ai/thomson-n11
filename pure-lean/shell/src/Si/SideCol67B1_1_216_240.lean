import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_216_240 : List Nat := [prismNat% 67000000010216,prismNat% 67000000010217,prismNat% 67000000010218,prismNat% 67000000010219,prismNat% 67000000010220,prismNat% 67000000010221,prismNat% 67000000010222,prismNat% 67000000010223,prismNat% 67000000010224,prismNat% 67000000010225,prismNat% 67000000010226,prismNat% 67000000010227,prismNat% 67000000010228,prismNat% 67000000010229,prismNat% 67000000010230,prismNat% 67000000010231,prismNat% 67000000010232,prismNat% 67000000010233,prismNat% 67000000010234,prismNat% 67000000010235,prismNat% 67000000010236,prismNat% 67000000010237,prismNat% 67000000010238,prismNat% 67000000010239]
def mass_1_216_240 : Int := Stream.word (prismNat% 67001011216240)
theorem proved_1_216_240 : Run g1 (trace g1 (zeros base)) base cols_1_216_240 mass_1_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_216_240
end
end Thomson.Prism.Route.B1.Side67
