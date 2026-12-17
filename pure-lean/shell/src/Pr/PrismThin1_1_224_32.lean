import PrismLayout1
import PrismNarrow
namespace Thomson.Prism.Route.B1
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_1_224_32 : List Nat := [x224,x225,x226,x227,x228,x229,x230,x231,x232,x233,x234,x235,x236,x237,x238,x239,x240,x241,x242,x243,x244,x245,x246,x247,x248,x249,x250,x251,x252,x253,x254,x255]
def target_1_224_32 : Int := Stream.word (prismNat% 4320110224)
theorem proof_1_224_32 : Run g1 (trace g1 (zeros base)) base xs_1_224_32 target_1_224_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_1_224_32
end
end Thomson.Prism.Route.B1
