import PrismLayout0
import PrismNarrow
namespace Thomson.Prism.Route.B0.Side73
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_172_197 : List Nat := [prismNat% 73000000000172,prismNat% 73000000000173,prismNat% 73000000000174,prismNat% 73000000000175,prismNat% 73000000000176,prismNat% 73000000000177,prismNat% 73000000000178,prismNat% 73000000000179,prismNat% 73000000000180,prismNat% 73000000000181,prismNat% 73000000000182,prismNat% 73000000000183,prismNat% 73000000000184,prismNat% 73000000000185,prismNat% 73000000000186,prismNat% 73000000000187,prismNat% 73000000000188,prismNat% 73000000000189,prismNat% 73000000000190,prismNat% 73000000000191,prismNat% 73000000000192,prismNat% 73000000000193,prismNat% 73000000000194,prismNat% 73000000000195,prismNat% 73000000000196]
def mass_0_172_197 : Int := Stream.word (prismNat% 73001000172197)
theorem proved_0_172_197 : Run g0 (trace g0 (zeros base)) base cols_0_172_197 mass_0_172_197 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_172_197
end
end Thomson.Prism.Route.B0.Side73
