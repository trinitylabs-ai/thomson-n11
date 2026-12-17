import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_216_240 : List Nat := [prismNat% 48000000010216,prismNat% 48000000010217,prismNat% 48000000010218,prismNat% 48000000010219,prismNat% 48000000010220,prismNat% 48000000010221,prismNat% 48000000010222,prismNat% 48000000010223,prismNat% 48000000010224,prismNat% 48000000010225,prismNat% 48000000010226,prismNat% 48000000010227,prismNat% 48000000010228,prismNat% 48000000010229,prismNat% 48000000010230,prismNat% 48000000010231,prismNat% 48000000010232,prismNat% 48000000010233,prismNat% 48000000010234,prismNat% 48000000010235,prismNat% 48000000010236,prismNat% 48000000010237,prismNat% 48000000010238,prismNat% 48000000010239]
def mass_0_216_240 : Int := Stream.word (prismNat% 48001010216240)
theorem proved_0_216_240 : Run g0 (trace g0 (zeros base)) base cols_0_216_240 mass_0_216_240 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_216_240
end
end Thomson.Prism.Route.B1.Side48
