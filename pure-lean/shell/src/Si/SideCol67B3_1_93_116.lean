import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_93_116 : List Nat := [prismNat% 67000000030093,prismNat% 67000000030094,prismNat% 67000000030095,prismNat% 67000000030096,prismNat% 67000000030097,prismNat% 67000000030098,prismNat% 67000000030099,prismNat% 67000000030100,prismNat% 67000000030101,prismNat% 67000000030102,prismNat% 67000000030103,prismNat% 67000000030104,prismNat% 67000000030105,prismNat% 67000000030106,prismNat% 67000000030107,prismNat% 67000000030108,prismNat% 67000000030109,prismNat% 67000000030110,prismNat% 67000000030111,prismNat% 67000000030112,prismNat% 67000000030113,prismNat% 67000000030114,prismNat% 67000000030115]
def mass_1_93_116 : Int := Stream.word (prismNat% 67001031093116)
theorem proved_1_93_116 : Run g1 (trace g1 (zeros base)) base cols_1_93_116 mass_1_93_116 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_93_116
end
end Thomson.Prism.Route.B3.Side67
