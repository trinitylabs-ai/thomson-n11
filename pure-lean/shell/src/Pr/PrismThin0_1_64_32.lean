import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_1_64_32 : List Nat := [x64,x65,x66,x67,x68,x69,x70,x71,x72,x73,x74,x75,x76,x77,x78,x79,x80,x81,x82,x83,x84,x85,x86,x87,x88,x89,x90,x91,x92,x93,x94,x95]
def target_1_64_32 : Int := Stream.word (prismNat% 4320010064)
theorem proof_1_64_32 : Run g1 (trace g1 (zeros base)) base xs_1_64_32 target_1_64_32 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_1_64_32
end
end Thomson.Prism.Route.B0
