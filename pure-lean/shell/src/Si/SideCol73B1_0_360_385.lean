import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_360_385 : List Nat := [prismNat% 73000000010360,prismNat% 73000000010361,prismNat% 73000000010362,prismNat% 73000000010363,prismNat% 73000000010364,prismNat% 73000000010365,prismNat% 73000000010366,prismNat% 73000000010367,prismNat% 73000000010368,prismNat% 73000000010369,prismNat% 73000000010370,prismNat% 73000000010371,prismNat% 73000000010372,prismNat% 73000000010373,prismNat% 73000000010374,prismNat% 73000000010375,prismNat% 73000000010376,prismNat% 73000000010377,prismNat% 73000000010378,prismNat% 73000000010379,prismNat% 73000000010380,prismNat% 73000000010381,prismNat% 73000000010382,prismNat% 73000000010383,prismNat% 73000000010384]
def mass_0_360_385 : Int := Stream.word (prismNat% 73001010360385)
theorem proved_0_360_385 : Run g0 (trace g0 (zeros base)) base cols_0_360_385 mass_0_360_385 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_360_385
end
end Thomson.Prism.Route.B1.Side73
