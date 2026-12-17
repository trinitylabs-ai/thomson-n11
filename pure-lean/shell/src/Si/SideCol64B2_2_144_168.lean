import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_144_168 : List Nat := [prismNat% 64000000020144,prismNat% 64000000020145,prismNat% 64000000020146,prismNat% 64000000020147,prismNat% 64000000020148,prismNat% 64000000020149,prismNat% 64000000020150,prismNat% 64000000020151,prismNat% 64000000020152,prismNat% 64000000020153,prismNat% 64000000020154,prismNat% 64000000020155,prismNat% 64000000020156,prismNat% 64000000020157,prismNat% 64000000020158,prismNat% 64000000020159,prismNat% 64000000020160,prismNat% 64000000020161,prismNat% 64000000020162,prismNat% 64000000020163,prismNat% 64000000020164,prismNat% 64000000020165,prismNat% 64000000020166,prismNat% 64000000020167]
def mass_2_144_168 : Int := Stream.word (prismNat% 64001022144168)
theorem proved_2_144_168 : Run g2 (trace g2 (zeros base)) base cols_2_144_168 mass_2_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_144_168
end
end Thomson.Prism.Route.B2.Side64
