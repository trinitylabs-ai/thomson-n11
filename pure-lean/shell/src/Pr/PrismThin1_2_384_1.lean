import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_384_1 : List Nat := [x384]
def target_2_384_1 : Int := Stream.word (prismNat% 4010120384)
theorem proof_2_384_1 : Run g2 (trace g2 (zeros base)) base xs_2_384_1 target_2_384_1 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_384_1
end
end Thomson.Prism.Route.B1
