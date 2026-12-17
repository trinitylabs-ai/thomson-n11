import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_16_16 : List Nat := [x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,x31]
def target_2_16_16 : Int := Stream.word (prismNat% 4160020016)
theorem proof_2_16_16 : Run g2 (trace g2 (zeros base)) base xs_2_16_16 target_2_16_16 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_16_16
end
end Thomson.Prism.Route.B0
