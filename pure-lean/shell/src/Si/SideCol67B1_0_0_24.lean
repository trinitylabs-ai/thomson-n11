import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_24 : List Nat := [prismNat% 67000000010000,prismNat% 67000000010001,prismNat% 67000000010002,prismNat% 67000000010003,prismNat% 67000000010004,prismNat% 67000000010005,prismNat% 67000000010006,prismNat% 67000000010007,prismNat% 67000000010008,prismNat% 67000000010009,prismNat% 67000000010010,prismNat% 67000000010011,prismNat% 67000000010012,prismNat% 67000000010013,prismNat% 67000000010014,prismNat% 67000000010015,prismNat% 67000000010016,prismNat% 67000000010017,prismNat% 67000000010018,prismNat% 67000000010019,prismNat% 67000000010020,prismNat% 67000000010021,prismNat% 67000000010022,prismNat% 67000000010023]
def mass_0_0_24 : Int := Stream.word (prismNat% 67001010000024)
theorem proved_0_0_24 : Run g0 (trace g0 (zeros base)) base cols_0_0_24 mass_0_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_0_24
end
end Thomson.Prism.Route.B1.Side67
