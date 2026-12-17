import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_93_116 : List Nat := [prismNat% 42000000030093,prismNat% 42000000030094,prismNat% 42000000030095,prismNat% 42000000030096,prismNat% 42000000030097,prismNat% 42000000030098,prismNat% 42000000030099,prismNat% 42000000030100,prismNat% 42000000030101,prismNat% 42000000030102,prismNat% 42000000030103,prismNat% 42000000030104,prismNat% 42000000030105,prismNat% 42000000030106,prismNat% 42000000030107,prismNat% 42000000030108,prismNat% 42000000030109,prismNat% 42000000030110,prismNat% 42000000030111,prismNat% 42000000030112,prismNat% 42000000030113,prismNat% 42000000030114,prismNat% 42000000030115]
def mass_0_93_116 : Int := Stream.word (prismNat% 42001030093116)
theorem proved_0_93_116 : Run g0 (trace g0 (zeros base)) base cols_0_93_116 mass_0_93_116 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_93_116
end
end Thomson.Prism.Route.B3.Side42
