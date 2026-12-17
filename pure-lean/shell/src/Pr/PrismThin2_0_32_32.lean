import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_0_32_32 : List Nat := [x32,x33,x34,x35,x36,x37,x38,x39,x40,x41,x42,x43,x44,x45,x46,x47,x48,x49,x50,x51,x52,x53,x54,x55,x56,x57,x58,x59,x60,x61,x62,x63]
def target_0_32_32 : Int := Stream.word (prismNat% 4320200032)
theorem proof_0_32_32 : Run g0 (trace g0 (zeros base)) base xs_0_32_32 target_0_32_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_0_32_32
end
end Thomson.Prism.Route.B2
