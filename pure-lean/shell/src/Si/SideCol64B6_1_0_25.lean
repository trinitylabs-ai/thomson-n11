import PrismLayout6
import PrismNarrow
namespace Thomson.Prism.Route.B6.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_25 : List Nat := [prismNat% 64000000060000,prismNat% 64000000060001,prismNat% 64000000060002,prismNat% 64000000060003,prismNat% 64000000060004,prismNat% 64000000060005,prismNat% 64000000060006,prismNat% 64000000060007,prismNat% 64000000060008,prismNat% 64000000060009,prismNat% 64000000060010,prismNat% 64000000060011,prismNat% 64000000060012,prismNat% 64000000060013,prismNat% 64000000060014,prismNat% 64000000060015,prismNat% 64000000060016,prismNat% 64000000060017,prismNat% 64000000060018,prismNat% 64000000060019,prismNat% 64000000060020,prismNat% 64000000060021,prismNat% 64000000060022,prismNat% 64000000060023,prismNat% 64000000060024]
def mass_1_0_25 : Int := Stream.word (prismNat% 64001061000025)
theorem proved_1_0_25 : Run g1 (trace g1 (zeros base)) base cols_1_0_25 mass_1_0_25 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_25
end
end Thomson.Prism.Route.B6.Side64
