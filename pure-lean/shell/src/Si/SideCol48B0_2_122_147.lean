import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side48
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_122_147 : List Nat := [prismNat% 48000000000122,prismNat% 48000000000123,prismNat% 48000000000124,prismNat% 48000000000125,prismNat% 48000000000126,prismNat% 48000000000127,prismNat% 48000000000128,prismNat% 48000000000129,prismNat% 48000000000130,prismNat% 48000000000131,prismNat% 48000000000132,prismNat% 48000000000133,prismNat% 48000000000134,prismNat% 48000000000135,prismNat% 48000000000136,prismNat% 48000000000137,prismNat% 48000000000138,prismNat% 48000000000139,prismNat% 48000000000140,prismNat% 48000000000141,prismNat% 48000000000142,prismNat% 48000000000143,prismNat% 48000000000144,prismNat% 48000000000145,prismNat% 48000000000146]
def mass_2_122_147 : Int := Stream.word (prismNat% 48001002122147)
theorem proved_2_122_147 : Run g2 (trace g2 (zeros base)) base cols_2_122_147 mass_2_122_147 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_122_147
end
end Thomson.Prism.Route.B0.Side48
