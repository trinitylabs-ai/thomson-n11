import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_172_197 : List Nat := [prismNat% 42000000000172,prismNat% 42000000000173,prismNat% 42000000000174,prismNat% 42000000000175,prismNat% 42000000000176,prismNat% 42000000000177,prismNat% 42000000000178,prismNat% 42000000000179,prismNat% 42000000000180,prismNat% 42000000000181,prismNat% 42000000000182,prismNat% 42000000000183,prismNat% 42000000000184,prismNat% 42000000000185,prismNat% 42000000000186,prismNat% 42000000000187,prismNat% 42000000000188,prismNat% 42000000000189,prismNat% 42000000000190,prismNat% 42000000000191,prismNat% 42000000000192,prismNat% 42000000000193,prismNat% 42000000000194,prismNat% 42000000000195,prismNat% 42000000000196]
def mass_0_172_197 : Int := Stream.word (prismNat% 42001000172197)
theorem proved_0_172_197 : Run g0 (trace g0 (zeros base)) base cols_0_172_197 mass_0_172_197 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_172_197
end
end Thomson.Prism.Route.B0.Side42
