import PrismLayout5
import PrismNarrow
namespace Thomson.Prism.Route.B5
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_1_32_18 : List Nat := [x32,x33,x34,x35,x36,x37,x38,x39,x40,x41,x42,x43,x44,x45,x46,x47,x48,x49]
def target_1_32_18 : Int := Stream.word (prismNat% 4180510032)
theorem proof_1_32_18 : Run g1 (trace g1 (zeros base)) base xs_1_32_18 target_1_32_18 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_1_32_18
end
end Thomson.Prism.Route.B5
