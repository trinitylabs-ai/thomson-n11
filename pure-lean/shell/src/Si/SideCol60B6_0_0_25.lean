import PrismLayout6
import PrismNarrow
namespace Thomson.Prism.Route.B6.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_25 : List Nat := [prismNat% 60000000060000,prismNat% 60000000060001,prismNat% 60000000060002,prismNat% 60000000060003,prismNat% 60000000060004,prismNat% 60000000060005,prismNat% 60000000060006,prismNat% 60000000060007,prismNat% 60000000060008,prismNat% 60000000060009,prismNat% 60000000060010,prismNat% 60000000060011,prismNat% 60000000060012,prismNat% 60000000060013,prismNat% 60000000060014,prismNat% 60000000060015,prismNat% 60000000060016,prismNat% 60000000060017,prismNat% 60000000060018,prismNat% 60000000060019,prismNat% 60000000060020,prismNat% 60000000060021,prismNat% 60000000060022,prismNat% 60000000060023,prismNat% 60000000060024]
def mass_0_0_25 : Int := Stream.word (prismNat% 60001060000025)
theorem proved_0_0_25 : Run g0 (trace g0 (zeros base)) base cols_0_0_25 mass_0_0_25 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_0_25
end
end Thomson.Prism.Route.B6.Side60
