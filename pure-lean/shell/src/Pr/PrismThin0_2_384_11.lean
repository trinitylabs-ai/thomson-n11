import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_2_384_11 : List Nat := [x384,x385,x386,x387,x388,x389,x390,x391,x392,x393,x394]
def target_2_384_11 : Int := Stream.word (prismNat% 4110020384)
theorem proof_2_384_11 : Run g2 (trace g2 (zeros base)) base xs_2_384_11 target_2_384_11 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_2_384_11
end
end Thomson.Prism.Route.B0
