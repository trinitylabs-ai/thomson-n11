import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_172_197 : List Nat := [prismNat% 64000000000172,prismNat% 64000000000173,prismNat% 64000000000174,prismNat% 64000000000175,prismNat% 64000000000176,prismNat% 64000000000177,prismNat% 64000000000178,prismNat% 64000000000179,prismNat% 64000000000180,prismNat% 64000000000181,prismNat% 64000000000182,prismNat% 64000000000183,prismNat% 64000000000184,prismNat% 64000000000185,prismNat% 64000000000186,prismNat% 64000000000187,prismNat% 64000000000188,prismNat% 64000000000189,prismNat% 64000000000190,prismNat% 64000000000191,prismNat% 64000000000192,prismNat% 64000000000193,prismNat% 64000000000194,prismNat% 64000000000195,prismNat% 64000000000196]
def mass_2_172_197 : Int := Stream.word (prismNat% 64001002172197)
theorem proved_2_172_197 : Run g2 (trace g2 (zeros base)) base cols_2_172_197 mass_2_172_197 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_172_197
end
end Thomson.Prism.Route.B0.Side64
