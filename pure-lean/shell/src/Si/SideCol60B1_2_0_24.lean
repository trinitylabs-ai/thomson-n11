import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_24 : List Nat := [prismNat% 60000000010000,prismNat% 60000000010001,prismNat% 60000000010002,prismNat% 60000000010003,prismNat% 60000000010004,prismNat% 60000000010005,prismNat% 60000000010006,prismNat% 60000000010007,prismNat% 60000000010008,prismNat% 60000000010009,prismNat% 60000000010010,prismNat% 60000000010011,prismNat% 60000000010012,prismNat% 60000000010013,prismNat% 60000000010014,prismNat% 60000000010015,prismNat% 60000000010016,prismNat% 60000000010017,prismNat% 60000000010018,prismNat% 60000000010019,prismNat% 60000000010020,prismNat% 60000000010021,prismNat% 60000000010022,prismNat% 60000000010023]
def mass_2_0_24 : Int := Stream.word (prismNat% 60001012000024)
theorem proved_2_0_24 : Run g2 (trace g2 (zeros base)) base cols_2_0_24 mass_2_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_24
end
end Thomson.Prism.Route.B1.Side60
