import PrismLayout0
namespace Thomson.Prism.Route.B0
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
def xs_0_0_8 : List Nat := [x0,x1,x2,x3,x4,x5,x6,x7]
def target_0_0_8 : Int := Int.ofNat (prismNat% 81000000)
theorem proof_0_0_8 : Run g0 (trace g0 (zeros base)) base xs_0_0_8 target_0_0_8 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proof_0_0_8
end
end Thomson.Prism.Route.B0
