import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_360_385 : List Nat := [prismNat% 60000000010360,prismNat% 60000000010361,prismNat% 60000000010362,prismNat% 60000000010363,prismNat% 60000000010364,prismNat% 60000000010365,prismNat% 60000000010366,prismNat% 60000000010367,prismNat% 60000000010368,prismNat% 60000000010369,prismNat% 60000000010370,prismNat% 60000000010371,prismNat% 60000000010372,prismNat% 60000000010373,prismNat% 60000000010374,prismNat% 60000000010375,prismNat% 60000000010376,prismNat% 60000000010377,prismNat% 60000000010378,prismNat% 60000000010379,prismNat% 60000000010380,prismNat% 60000000010381,prismNat% 60000000010382,prismNat% 60000000010383,prismNat% 60000000010384]
def mass_1_360_385 : Int := Stream.word (prismNat% 60001011360385)
theorem proved_1_360_385 : Run g1 (trace g1 (zeros base)) base cols_1_360_385 mass_1_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_360_385
end
end Thomson.Prism.Route.B1.Side60
