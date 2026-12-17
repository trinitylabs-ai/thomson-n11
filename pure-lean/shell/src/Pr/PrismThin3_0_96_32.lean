import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_0_96_32 : List Nat := [x96,x97,x98,x99,x100,x101,x102,x103,x104,x105,x106,x107,x108,x109,x110,x111,x112,x113,x114,x115,x116,x117,x118,x119,x120,x121,x122,x123,x124,x125,x126,x127]
def target_0_96_32 : Int := Stream.word (prismNat% 4320300096)
theorem proof_0_96_32 : Run g0 (trace g0 (zeros base)) base xs_0_96_32 target_0_96_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_0_96_32
end
end Thomson.Prism.Route.B3
