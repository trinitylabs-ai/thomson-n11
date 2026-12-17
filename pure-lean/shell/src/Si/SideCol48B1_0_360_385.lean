import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_360_385 : List Nat := [prismNat% 48000000010360,prismNat% 48000000010361,prismNat% 48000000010362,prismNat% 48000000010363,prismNat% 48000000010364,prismNat% 48000000010365,prismNat% 48000000010366,prismNat% 48000000010367,prismNat% 48000000010368,prismNat% 48000000010369,prismNat% 48000000010370,prismNat% 48000000010371,prismNat% 48000000010372,prismNat% 48000000010373,prismNat% 48000000010374,prismNat% 48000000010375,prismNat% 48000000010376,prismNat% 48000000010377,prismNat% 48000000010378,prismNat% 48000000010379,prismNat% 48000000010380,prismNat% 48000000010381,prismNat% 48000000010382,prismNat% 48000000010383,prismNat% 48000000010384]
def mass_0_360_385 : Int := Stream.word (prismNat% 48001010360385)
theorem proved_0_360_385 : Run g0 (trace g0 (zeros base)) base cols_0_360_385 mass_0_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_360_385
end
end Thomson.Prism.Route.B1.Side48
