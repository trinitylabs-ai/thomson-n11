import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_24 : List Nat := [prismNat% 73000000010000,prismNat% 73000000010001,prismNat% 73000000010002,prismNat% 73000000010003,prismNat% 73000000010004,prismNat% 73000000010005,prismNat% 73000000010006,prismNat% 73000000010007,prismNat% 73000000010008,prismNat% 73000000010009,prismNat% 73000000010010,prismNat% 73000000010011,prismNat% 73000000010012,prismNat% 73000000010013,prismNat% 73000000010014,prismNat% 73000000010015,prismNat% 73000000010016,prismNat% 73000000010017,prismNat% 73000000010018,prismNat% 73000000010019,prismNat% 73000000010020,prismNat% 73000000010021,prismNat% 73000000010022,prismNat% 73000000010023]
def mass_1_0_24 : Int := Stream.word (prismNat% 73001011000024)
theorem proved_1_0_24 : Run g1 (trace g1 (zeros base)) base cols_1_0_24 mass_1_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_24
end
end Thomson.Prism.Route.B1.Side73
