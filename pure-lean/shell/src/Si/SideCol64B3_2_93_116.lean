import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_93_116 : List Nat := [prismNat% 64000000030093,prismNat% 64000000030094,prismNat% 64000000030095,prismNat% 64000000030096,prismNat% 64000000030097,prismNat% 64000000030098,prismNat% 64000000030099,prismNat% 64000000030100,prismNat% 64000000030101,prismNat% 64000000030102,prismNat% 64000000030103,prismNat% 64000000030104,prismNat% 64000000030105,prismNat% 64000000030106,prismNat% 64000000030107,prismNat% 64000000030108,prismNat% 64000000030109,prismNat% 64000000030110,prismNat% 64000000030111,prismNat% 64000000030112,prismNat% 64000000030113,prismNat% 64000000030114,prismNat% 64000000030115]
def mass_2_93_116 : Int := Stream.word (prismNat% 64001032093116)
theorem proved_2_93_116 : Run g2 (trace g2 (zeros base)) base cols_2_93_116 mass_2_93_116 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_93_116
end
end Thomson.Prism.Route.B3.Side64
