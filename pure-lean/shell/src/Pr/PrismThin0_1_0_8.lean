import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_1_0_8 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7]
def target_1_0_8 : Int := Stream.word (prismNat% 4080010000)
theorem proof_1_0_8 : Run g1 (trace g1 (zeros base)) base xs_1_0_8 target_1_0_8 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_1_0_8
end
end Thomson.Prism.Route.B0
