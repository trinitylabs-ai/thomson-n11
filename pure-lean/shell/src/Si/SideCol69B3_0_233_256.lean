import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_233_256 : List Nat := [prismNat% 69000000030233,prismNat% 69000000030234,prismNat% 69000000030235,prismNat% 69000000030236,prismNat% 69000000030237,prismNat% 69000000030238,prismNat% 69000000030239,prismNat% 69000000030240,prismNat% 69000000030241,prismNat% 69000000030242,prismNat% 69000000030243,prismNat% 69000000030244,prismNat% 69000000030245,prismNat% 69000000030246,prismNat% 69000000030247,prismNat% 69000000030248,prismNat% 69000000030249,prismNat% 69000000030250,prismNat% 69000000030251,prismNat% 69000000030252,prismNat% 69000000030253,prismNat% 69000000030254,prismNat% 69000000030255]
def mass_0_233_256 : Int := Stream.word (prismNat% 69001030233256)
theorem proved_0_233_256 : Run g0 (trace g0 (zeros base)) base cols_0_233_256 mass_0_233_256 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_233_256
end
end Thomson.Prism.Route.B3.Side69
