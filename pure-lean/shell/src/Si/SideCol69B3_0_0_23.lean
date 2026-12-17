import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side69
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_23 : List Nat := [prismNat% 69000000030000,prismNat% 69000000030001,prismNat% 69000000030002,prismNat% 69000000030003,prismNat% 69000000030004,prismNat% 69000000030005,prismNat% 69000000030006,prismNat% 69000000030007,prismNat% 69000000030008,prismNat% 69000000030009,prismNat% 69000000030010,prismNat% 69000000030011,prismNat% 69000000030012,prismNat% 69000000030013,prismNat% 69000000030014,prismNat% 69000000030015,prismNat% 69000000030016,prismNat% 69000000030017,prismNat% 69000000030018,prismNat% 69000000030019,prismNat% 69000000030020,prismNat% 69000000030021,prismNat% 69000000030022]
def mass_0_0_23 : Int := Stream.word (prismNat% 69001030000023)
theorem proved_0_0_23 : Run g0 (trace g0 (zeros base)) base cols_0_0_23 mass_0_0_23 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_0_23
end
end Thomson.Prism.Route.B3.Side69
