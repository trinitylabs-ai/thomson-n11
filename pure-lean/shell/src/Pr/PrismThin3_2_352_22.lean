import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_352_22 : List Nat := [x352,x353,x354,x355,x356,x357,x358,x359,x360,x361,x362,x363,x364,x365,x366,x367,x368,x369,x370,x371,x372,x373]
def target_2_352_22 : Int := Stream.word (prismNat% 4220320352)
theorem proof_2_352_22 : Run g2 (trace g2 (zeros base)) base xs_2_352_22 target_2_352_22 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_352_22
end
end Thomson.Prism.Route.B3
