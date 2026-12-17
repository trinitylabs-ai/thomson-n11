import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_280_303 : List Nat := [prismNat% 67000000030280,prismNat% 67000000030281,prismNat% 67000000030282,prismNat% 67000000030283,prismNat% 67000000030284,prismNat% 67000000030285,prismNat% 67000000030286,prismNat% 67000000030287,prismNat% 67000000030288,prismNat% 67000000030289,prismNat% 67000000030290,prismNat% 67000000030291,prismNat% 67000000030292,prismNat% 67000000030293,prismNat% 67000000030294,prismNat% 67000000030295,prismNat% 67000000030296,prismNat% 67000000030297,prismNat% 67000000030298,prismNat% 67000000030299,prismNat% 67000000030300,prismNat% 67000000030301,prismNat% 67000000030302]
def mass_0_280_303 : Int := Stream.word (prismNat% 67001030280303)
theorem proved_0_280_303 : Run g0 (trace g0 (zeros base)) base cols_0_280_303 mass_0_280_303 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_280_303
end
end Thomson.Prism.Route.B3.Side67
