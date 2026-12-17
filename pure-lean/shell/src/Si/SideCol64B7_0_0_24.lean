import PrismLayout7
import PrismNarrow
namespace Thomson.Prism.Route.B7.Side64
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_0_0_24 : List Nat := [prismNat% 64000000070000,prismNat% 64000000070001,prismNat% 64000000070002,prismNat% 64000000070003,prismNat% 64000000070004,prismNat% 64000000070005,prismNat% 64000000070006,prismNat% 64000000070007,prismNat% 64000000070008,prismNat% 64000000070009,prismNat% 64000000070010,prismNat% 64000000070011,prismNat% 64000000070012,prismNat% 64000000070013,prismNat% 64000000070014,prismNat% 64000000070015,prismNat% 64000000070016,prismNat% 64000000070017,prismNat% 64000000070018,prismNat% 64000000070019,prismNat% 64000000070020,prismNat% 64000000070021,prismNat% 64000000070022,prismNat% 64000000070023]
def mass_0_0_24 : Int := Stream.word (prismNat% 64001070000024)
theorem proved_0_0_24 : Run g0 (trace g0 (zeros base)) base cols_0_0_24 mass_0_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_0_0_24
end
end Thomson.Prism.Route.B7.Side64
