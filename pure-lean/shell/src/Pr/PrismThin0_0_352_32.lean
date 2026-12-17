import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_0_352_32 : List Nat := [x352,x353,x354,x355,x356,x357,x358,x359,x360,x361,x362,x363,x364,x365,x366,x367,x368,x369,x370,x371,x372,x373,x374,x375,x376,x377,x378,x379,x380,x381,x382,x383]
def target_0_352_32 : Int := Stream.word (prismNat% 4320000352)
theorem proof_0_352_32 : Run g0 (trace g0 (zeros base)) base xs_0_352_32 target_0_352_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_0_352_32
end
end Thomson.Prism.Route.B0
