import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_0_256_32 : List Nat := [x256,x257,x258,x259,x260,x261,x262,x263,x264,x265,x266,x267,x268,x269,x270,x271,x272,x273,x274,x275,x276,x277,x278,x279,x280,x281,x282,x283,x284,x285,x286,x287]
def target_0_256_32 : Int := Stream.word (prismNat% 4320200256)
theorem proof_0_256_32 : Run g0 (trace g0 (zeros base)) base xs_0_256_32 target_0_256_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_0_256_32
end
end Thomson.Prism.Route.B2
