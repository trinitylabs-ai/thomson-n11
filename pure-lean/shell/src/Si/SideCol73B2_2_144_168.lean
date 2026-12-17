import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_144_168 : List Nat := [prismNat% 73000000020144,prismNat% 73000000020145,prismNat% 73000000020146,prismNat% 73000000020147,prismNat% 73000000020148,prismNat% 73000000020149,prismNat% 73000000020150,prismNat% 73000000020151,prismNat% 73000000020152,prismNat% 73000000020153,prismNat% 73000000020154,prismNat% 73000000020155,prismNat% 73000000020156,prismNat% 73000000020157,prismNat% 73000000020158,prismNat% 73000000020159,prismNat% 73000000020160,prismNat% 73000000020161,prismNat% 73000000020162,prismNat% 73000000020163,prismNat% 73000000020164,prismNat% 73000000020165,prismNat% 73000000020166,prismNat% 73000000020167]
def mass_2_144_168 : Int := Stream.word (prismNat% 73001022144168)
theorem proved_2_144_168 : Run g2 (trace g2 (zeros base)) base cols_2_144_168 mass_2_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_144_168
end
end Thomson.Prism.Route.B2.Side73
