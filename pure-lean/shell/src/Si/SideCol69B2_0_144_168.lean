import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_144_168 : List Nat := [prismNat% 69000000020144,prismNat% 69000000020145,prismNat% 69000000020146,prismNat% 69000000020147,prismNat% 69000000020148,prismNat% 69000000020149,prismNat% 69000000020150,prismNat% 69000000020151,prismNat% 69000000020152,prismNat% 69000000020153,prismNat% 69000000020154,prismNat% 69000000020155,prismNat% 69000000020156,prismNat% 69000000020157,prismNat% 69000000020158,prismNat% 69000000020159,prismNat% 69000000020160,prismNat% 69000000020161,prismNat% 69000000020162,prismNat% 69000000020163,prismNat% 69000000020164,prismNat% 69000000020165,prismNat% 69000000020166,prismNat% 69000000020167]
def mass_0_144_168 : Int := Stream.word (prismNat% 69001020144168)
theorem proved_0_144_168 : Run g0 (trace g0 (zeros base)) base cols_0_144_168 mass_0_144_168 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_144_168
end
end Thomson.Prism.Route.B2.Side69
