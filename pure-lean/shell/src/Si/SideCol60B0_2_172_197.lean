import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_172_197 : List Nat := [prismNat% 60000000000172,prismNat% 60000000000173,prismNat% 60000000000174,prismNat% 60000000000175,prismNat% 60000000000176,prismNat% 60000000000177,prismNat% 60000000000178,prismNat% 60000000000179,prismNat% 60000000000180,prismNat% 60000000000181,prismNat% 60000000000182,prismNat% 60000000000183,prismNat% 60000000000184,prismNat% 60000000000185,prismNat% 60000000000186,prismNat% 60000000000187,prismNat% 60000000000188,prismNat% 60000000000189,prismNat% 60000000000190,prismNat% 60000000000191,prismNat% 60000000000192,prismNat% 60000000000193,prismNat% 60000000000194,prismNat% 60000000000195,prismNat% 60000000000196]
def mass_2_172_197 : Int := Stream.word (prismNat% 60001002172197)
theorem proved_2_172_197 : Run g2 (trace g2 (zeros base)) base cols_2_172_197 mass_2_172_197 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_172_197
end
end Thomson.Prism.Route.B0.Side60
