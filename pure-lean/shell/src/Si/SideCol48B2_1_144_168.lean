import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_144_168 : List Nat := [prismNat% 48000000020144,prismNat% 48000000020145,prismNat% 48000000020146,prismNat% 48000000020147,prismNat% 48000000020148,prismNat% 48000000020149,prismNat% 48000000020150,prismNat% 48000000020151,prismNat% 48000000020152,prismNat% 48000000020153,prismNat% 48000000020154,prismNat% 48000000020155,prismNat% 48000000020156,prismNat% 48000000020157,prismNat% 48000000020158,prismNat% 48000000020159,prismNat% 48000000020160,prismNat% 48000000020161,prismNat% 48000000020162,prismNat% 48000000020163,prismNat% 48000000020164,prismNat% 48000000020165,prismNat% 48000000020166,prismNat% 48000000020167]
def mass_1_144_168 : Int := Stream.word (prismNat% 48001021144168)
theorem proved_1_144_168 : Run g1 (trace g1 (zeros base)) base cols_1_144_168 mass_1_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_144_168
end
end Thomson.Prism.Route.B2.Side48
