import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_360_385 : List Nat := [prismNat% 42000000010360,prismNat% 42000000010361,prismNat% 42000000010362,prismNat% 42000000010363,prismNat% 42000000010364,prismNat% 42000000010365,prismNat% 42000000010366,prismNat% 42000000010367,prismNat% 42000000010368,prismNat% 42000000010369,prismNat% 42000000010370,prismNat% 42000000010371,prismNat% 42000000010372,prismNat% 42000000010373,prismNat% 42000000010374,prismNat% 42000000010375,prismNat% 42000000010376,prismNat% 42000000010377,prismNat% 42000000010378,prismNat% 42000000010379,prismNat% 42000000010380,prismNat% 42000000010381,prismNat% 42000000010382,prismNat% 42000000010383,prismNat% 42000000010384]
def mass_2_360_385 : Int := Stream.word (prismNat% 42001012360385)
theorem proved_2_360_385 : Run g2 (trace g2 (zeros base)) base cols_2_360_385 mass_2_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_360_385
end
end Thomson.Prism.Route.B1.Side42
