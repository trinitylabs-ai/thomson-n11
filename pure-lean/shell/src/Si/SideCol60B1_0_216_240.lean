import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_216_240 : List Nat := [prismNat% 60000000010216,prismNat% 60000000010217,prismNat% 60000000010218,prismNat% 60000000010219,prismNat% 60000000010220,prismNat% 60000000010221,prismNat% 60000000010222,prismNat% 60000000010223,prismNat% 60000000010224,prismNat% 60000000010225,prismNat% 60000000010226,prismNat% 60000000010227,prismNat% 60000000010228,prismNat% 60000000010229,prismNat% 60000000010230,prismNat% 60000000010231,prismNat% 60000000010232,prismNat% 60000000010233,prismNat% 60000000010234,prismNat% 60000000010235,prismNat% 60000000010236,prismNat% 60000000010237,prismNat% 60000000010238,prismNat% 60000000010239]
def mass_0_216_240 : Int := Stream.word (prismNat% 60001010216240)
theorem proved_0_216_240 : Run g0 (trace g0 (zeros base)) base cols_0_216_240 mass_0_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_216_240
end
end Thomson.Prism.Route.B1.Side60
