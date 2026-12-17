import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_116_140 : List Nat := [prismNat% 60000000030116,prismNat% 60000000030117,prismNat% 60000000030118,prismNat% 60000000030119,prismNat% 60000000030120,prismNat% 60000000030121,prismNat% 60000000030122,prismNat% 60000000030123,prismNat% 60000000030124,prismNat% 60000000030125,prismNat% 60000000030126,prismNat% 60000000030127,prismNat% 60000000030128,prismNat% 60000000030129,prismNat% 60000000030130,prismNat% 60000000030131,prismNat% 60000000030132,prismNat% 60000000030133,prismNat% 60000000030134,prismNat% 60000000030135,prismNat% 60000000030136,prismNat% 60000000030137,prismNat% 60000000030138,prismNat% 60000000030139]
def mass_0_116_140 : Int := Stream.word (prismNat% 60001030116140)
theorem proved_0_116_140 : Run g0 (trace g0 (zeros base)) base cols_0_116_140 mass_0_116_140 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_116_140
end
end Thomson.Prism.Route.B3.Side60
