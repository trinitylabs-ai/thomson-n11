import PrismLayout3
import PrismNarrow
namespace Thomson.Prism.Route.B3.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_23 : List Nat := [prismNat% 60000000030000,prismNat% 60000000030001,prismNat% 60000000030002,prismNat% 60000000030003,prismNat% 60000000030004,prismNat% 60000000030005,prismNat% 60000000030006,prismNat% 60000000030007,prismNat% 60000000030008,prismNat% 60000000030009,prismNat% 60000000030010,prismNat% 60000000030011,prismNat% 60000000030012,prismNat% 60000000030013,prismNat% 60000000030014,prismNat% 60000000030015,prismNat% 60000000030016,prismNat% 60000000030017,prismNat% 60000000030018,prismNat% 60000000030019,prismNat% 60000000030020,prismNat% 60000000030021,prismNat% 60000000030022]
def mass_0_0_23 : Int := Stream.word (prismNat% 60001030000023)
theorem proved_0_0_23 : Run g0 (trace g0 (zeros base)) base cols_0_0_23 mass_0_0_23 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_0_23
end
end Thomson.Prism.Route.B3.Side60
