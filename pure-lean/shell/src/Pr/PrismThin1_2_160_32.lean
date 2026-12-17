import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_160_32 : List Nat := [x160,x161,x162,x163,x164,x165,x166,x167,x168,x169,x170,x171,x172,x173,x174,x175,x176,x177,x178,x179,x180,x181,x182,x183,x184,x185,x186,x187,x188,x189,x190,x191]
def target_2_160_32 : Int := Stream.word (prismNat% 4320120160)
theorem proof_2_160_32 : Run g2 (trace g2 (zeros base)) base xs_2_160_32 target_2_160_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_160_32
end
end Thomson.Prism.Route.B1
