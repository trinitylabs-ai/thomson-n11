import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_256_280 : List Nat := [prismNat% 42000000030256,prismNat% 42000000030257,prismNat% 42000000030258,prismNat% 42000000030259,prismNat% 42000000030260,prismNat% 42000000030261,prismNat% 42000000030262,prismNat% 42000000030263,prismNat% 42000000030264,prismNat% 42000000030265,prismNat% 42000000030266,prismNat% 42000000030267,prismNat% 42000000030268,prismNat% 42000000030269,prismNat% 42000000030270,prismNat% 42000000030271,prismNat% 42000000030272,prismNat% 42000000030273,prismNat% 42000000030274,prismNat% 42000000030275,prismNat% 42000000030276,prismNat% 42000000030277,prismNat% 42000000030278,prismNat% 42000000030279]
def mass_2_256_280 : Int := Stream.word (prismNat% 42001032256280)
theorem proved_2_256_280 : Run g2 (trace g2 (zeros base)) base cols_2_256_280 mass_2_256_280 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_256_280
end
end Thomson.Prism.Route.B3.Side42
