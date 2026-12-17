import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side42
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_23 : List Nat := [prismNat% 42000000030000,prismNat% 42000000030001,prismNat% 42000000030002,prismNat% 42000000030003,prismNat% 42000000030004,prismNat% 42000000030005,prismNat% 42000000030006,prismNat% 42000000030007,prismNat% 42000000030008,prismNat% 42000000030009,prismNat% 42000000030010,prismNat% 42000000030011,prismNat% 42000000030012,prismNat% 42000000030013,prismNat% 42000000030014,prismNat% 42000000030015,prismNat% 42000000030016,prismNat% 42000000030017,prismNat% 42000000030018,prismNat% 42000000030019,prismNat% 42000000030020,prismNat% 42000000030021,prismNat% 42000000030022]
def mass_1_0_23 : Int := Stream.word (prismNat% 42001031000023)
theorem proved_1_0_23 : Run g1 (trace g1 (zeros base)) base cols_1_0_23 mass_1_0_23 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_23
end
end Thomson.Prism.Route.B3.Side42
