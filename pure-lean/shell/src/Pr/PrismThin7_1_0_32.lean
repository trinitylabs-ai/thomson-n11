import PrismLayout7
import PrismNarrow
namespace Thomson.Prism.Route.B7
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_1_0_32 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25,x26,x27,x28,x29,x30,x31]
def target_1_0_32 : Int := Stream.word (prismNat% 4320710000)
theorem proof_1_0_32 : Run g1 (trace g1 (zeros base)) base xs_1_0_32 target_1_0_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_1_0_32
end
end Thomson.Prism.Route.B7
