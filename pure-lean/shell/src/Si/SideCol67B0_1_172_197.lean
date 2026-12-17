import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_172_197 : List Nat := [prismNat% 67000000000172,prismNat% 67000000000173,prismNat% 67000000000174,prismNat% 67000000000175,prismNat% 67000000000176,prismNat% 67000000000177,prismNat% 67000000000178,prismNat% 67000000000179,prismNat% 67000000000180,prismNat% 67000000000181,prismNat% 67000000000182,prismNat% 67000000000183,prismNat% 67000000000184,prismNat% 67000000000185,prismNat% 67000000000186,prismNat% 67000000000187,prismNat% 67000000000188,prismNat% 67000000000189,prismNat% 67000000000190,prismNat% 67000000000191,prismNat% 67000000000192,prismNat% 67000000000193,prismNat% 67000000000194,prismNat% 67000000000195,prismNat% 67000000000196]
def mass_1_172_197 : Int := Stream.word (prismNat% 67001001172197)
theorem proved_1_172_197 : Run g1 (trace g1 (zeros base)) base cols_1_172_197 mass_1_172_197 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_172_197
end
end Thomson.Prism.Route.B0.Side67
