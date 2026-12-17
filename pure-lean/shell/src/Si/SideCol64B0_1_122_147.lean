import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_122_147 : List Nat := [prismNat% 64000000000122,prismNat% 64000000000123,prismNat% 64000000000124,prismNat% 64000000000125,prismNat% 64000000000126,prismNat% 64000000000127,prismNat% 64000000000128,prismNat% 64000000000129,prismNat% 64000000000130,prismNat% 64000000000131,prismNat% 64000000000132,prismNat% 64000000000133,prismNat% 64000000000134,prismNat% 64000000000135,prismNat% 64000000000136,prismNat% 64000000000137,prismNat% 64000000000138,prismNat% 64000000000139,prismNat% 64000000000140,prismNat% 64000000000141,prismNat% 64000000000142,prismNat% 64000000000143,prismNat% 64000000000144,prismNat% 64000000000145,prismNat% 64000000000146]
def mass_1_122_147 : Int := Stream.word (prismNat% 64001001122147)
theorem proved_1_122_147 : Run g1 (trace g1 (zeros base)) base cols_1_122_147 mass_1_122_147 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_122_147
end
end Thomson.Prism.Route.B0.Side64
