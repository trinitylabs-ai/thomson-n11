import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_1_384_1 : List Nat := [x384]
def target_1_384_1 : Int := Stream.word (prismNat% 4010210384)
theorem proof_1_384_1 : Run g1 (trace g1 (zeros base)) base xs_1_384_1 target_1_384_1 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_1_384_1
end
end Thomson.Prism.Route.B2
