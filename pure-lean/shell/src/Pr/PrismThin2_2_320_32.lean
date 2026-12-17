import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_320_32 : List Nat := [x320,x321,x322,x323,x324,x325,x326,x327,x328,x329,x330,x331,x332,x333,x334,x335,x336,x337,x338,x339,x340,x341,x342,x343,x344,x345,x346,x347,x348,x349,x350,x351]
def target_2_320_32 : Int := Stream.word (prismNat% 4320220320)
theorem proof_2_320_32 : Run g2 (trace g2 (zeros base)) base xs_2_320_32 target_2_320_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_320_32
end
end Thomson.Prism.Route.B2
