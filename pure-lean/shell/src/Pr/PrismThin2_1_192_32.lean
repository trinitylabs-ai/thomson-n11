import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_1_192_32 : List Nat := [x192,x193,x194,x195,x196,x197,x198,x199,x200,x201,x202,x203,x204,x205,x206,x207,x208,x209,x210,x211,x212,x213,x214,x215,x216,x217,x218,x219,x220,x221,x222,x223]
def target_1_192_32 : Int := Stream.word (prismNat% 4320210192)
theorem proof_1_192_32 : Run g1 (trace g1 (zeros base)) base xs_1_192_32 target_1_192_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_1_192_32
end
end Thomson.Prism.Route.B2
