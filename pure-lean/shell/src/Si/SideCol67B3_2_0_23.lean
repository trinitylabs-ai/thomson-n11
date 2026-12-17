import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_23 : List Nat := [prismNat% 67000000030000,prismNat% 67000000030001,prismNat% 67000000030002,prismNat% 67000000030003,prismNat% 67000000030004,prismNat% 67000000030005,prismNat% 67000000030006,prismNat% 67000000030007,prismNat% 67000000030008,prismNat% 67000000030009,prismNat% 67000000030010,prismNat% 67000000030011,prismNat% 67000000030012,prismNat% 67000000030013,prismNat% 67000000030014,prismNat% 67000000030015,prismNat% 67000000030016,prismNat% 67000000030017,prismNat% 67000000030018,prismNat% 67000000030019,prismNat% 67000000030020,prismNat% 67000000030021,prismNat% 67000000030022]
def mass_2_0_23 : Int := Stream.word (prismNat% 67001032000023)
theorem proved_2_0_23 : Run g2 (trace g2 (zeros base)) base cols_2_0_23 mass_2_0_23 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_23
end
end Thomson.Prism.Route.B3.Side67
