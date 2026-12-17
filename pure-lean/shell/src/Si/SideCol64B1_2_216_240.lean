import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_216_240 : List Nat := [prismNat% 64000000010216,prismNat% 64000000010217,prismNat% 64000000010218,prismNat% 64000000010219,prismNat% 64000000010220,prismNat% 64000000010221,prismNat% 64000000010222,prismNat% 64000000010223,prismNat% 64000000010224,prismNat% 64000000010225,prismNat% 64000000010226,prismNat% 64000000010227,prismNat% 64000000010228,prismNat% 64000000010229,prismNat% 64000000010230,prismNat% 64000000010231,prismNat% 64000000010232,prismNat% 64000000010233,prismNat% 64000000010234,prismNat% 64000000010235,prismNat% 64000000010236,prismNat% 64000000010237,prismNat% 64000000010238,prismNat% 64000000010239]
def mass_2_216_240 : Int := Stream.word (prismNat% 64001012216240)
theorem proved_2_216_240 : Run g2 (trace g2 (zeros base)) base cols_2_216_240 mass_2_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_216_240
end
end Thomson.Prism.Route.B1.Side64
