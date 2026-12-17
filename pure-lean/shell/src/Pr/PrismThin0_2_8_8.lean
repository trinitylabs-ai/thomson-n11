import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_8_8 : List Nat := [x8,x9,x10,x11,x12,x13,x14,x15]
def target_2_8_8 : Int := Stream.word (prismNat% 4080020008)
theorem proof_2_8_8 : Run g2 (trace g2 (zeros base)) base xs_2_8_8 target_2_8_8 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_8_8
end
end Thomson.Prism.Route.B0
