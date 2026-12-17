import PrismLayout6
import PrismNarrow
namespace Thomson.Prism.Route.B6.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_25 : List Nat := [prismNat% 67000000060000,prismNat% 67000000060001,prismNat% 67000000060002,prismNat% 67000000060003,prismNat% 67000000060004,prismNat% 67000000060005,prismNat% 67000000060006,prismNat% 67000000060007,prismNat% 67000000060008,prismNat% 67000000060009,prismNat% 67000000060010,prismNat% 67000000060011,prismNat% 67000000060012,prismNat% 67000000060013,prismNat% 67000000060014,prismNat% 67000000060015,prismNat% 67000000060016,prismNat% 67000000060017,prismNat% 67000000060018,prismNat% 67000000060019,prismNat% 67000000060020,prismNat% 67000000060021,prismNat% 67000000060022,prismNat% 67000000060023,prismNat% 67000000060024]
def mass_1_0_25 : Int := Stream.word (prismNat% 67001061000025)
theorem proved_1_0_25 : Run g1 (trace g1 (zeros base)) base cols_1_0_25 mass_1_0_25 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_25
end
end Thomson.Prism.Route.B6.Side67
