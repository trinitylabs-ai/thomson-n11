import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_0_128_32 : List Nat := [x128,x129,x130,x131,x132,x133,x134,x135,x136,x137,x138,x139,x140,x141,x142,x143,x144,x145,x146,x147,x148,x149,x150,x151,x152,x153,x154,x155,x156,x157,x158,x159]
def target_0_128_32 : Int := Stream.word (prismNat% 4320000128)
theorem proof_0_128_32 : Run g0 (trace g0 (zeros base)) base xs_0_128_32 target_0_128_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_0_128_32
end
end Thomson.Prism.Route.B0
