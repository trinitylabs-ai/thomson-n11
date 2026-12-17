import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_122_147 : List Nat := [prismNat% 67000000000122,prismNat% 67000000000123,prismNat% 67000000000124,prismNat% 67000000000125,prismNat% 67000000000126,prismNat% 67000000000127,prismNat% 67000000000128,prismNat% 67000000000129,prismNat% 67000000000130,prismNat% 67000000000131,prismNat% 67000000000132,prismNat% 67000000000133,prismNat% 67000000000134,prismNat% 67000000000135,prismNat% 67000000000136,prismNat% 67000000000137,prismNat% 67000000000138,prismNat% 67000000000139,prismNat% 67000000000140,prismNat% 67000000000141,prismNat% 67000000000142,prismNat% 67000000000143,prismNat% 67000000000144,prismNat% 67000000000145,prismNat% 67000000000146]
def mass_0_122_147 : Int := Stream.word (prismNat% 67001000122147)
theorem proved_0_122_147 : Run g0 (trace g0 (zeros base)) base cols_0_122_147 mass_0_122_147 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_122_147
end
end Thomson.Prism.Route.B0.Side67
