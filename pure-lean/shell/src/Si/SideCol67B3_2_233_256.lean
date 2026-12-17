import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_233_256 : List Nat := [prismNat% 67000000030233,prismNat% 67000000030234,prismNat% 67000000030235,prismNat% 67000000030236,prismNat% 67000000030237,prismNat% 67000000030238,prismNat% 67000000030239,prismNat% 67000000030240,prismNat% 67000000030241,prismNat% 67000000030242,prismNat% 67000000030243,prismNat% 67000000030244,prismNat% 67000000030245,prismNat% 67000000030246,prismNat% 67000000030247,prismNat% 67000000030248,prismNat% 67000000030249,prismNat% 67000000030250,prismNat% 67000000030251,prismNat% 67000000030252,prismNat% 67000000030253,prismNat% 67000000030254,prismNat% 67000000030255]
def mass_2_233_256 : Int := Stream.word (prismNat% 67001032233256)
theorem proved_2_233_256 : Run g2 (trace g2 (zeros base)) base cols_2_233_256 mass_2_233_256 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_233_256
end
end Thomson.Prism.Route.B3.Side67
