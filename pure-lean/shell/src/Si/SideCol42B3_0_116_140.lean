import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_116_140 : List Nat := [prismNat% 42000000030116,prismNat% 42000000030117,prismNat% 42000000030118,prismNat% 42000000030119,prismNat% 42000000030120,prismNat% 42000000030121,prismNat% 42000000030122,prismNat% 42000000030123,prismNat% 42000000030124,prismNat% 42000000030125,prismNat% 42000000030126,prismNat% 42000000030127,prismNat% 42000000030128,prismNat% 42000000030129,prismNat% 42000000030130,prismNat% 42000000030131,prismNat% 42000000030132,prismNat% 42000000030133,prismNat% 42000000030134,prismNat% 42000000030135,prismNat% 42000000030136,prismNat% 42000000030137,prismNat% 42000000030138,prismNat% 42000000030139]
def mass_0_116_140 : Int := Stream.word (prismNat% 42001030116140)
theorem proved_0_116_140 : Run g0 (trace g0 (zeros base)) base cols_0_116_140 mass_0_116_140 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_116_140
end
end Thomson.Prism.Route.B3.Side42
