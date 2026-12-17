import PrismLayout7
import PrismNarrow
namespace Thomson.Prism.Route.B7.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_24 : List Nat := [prismNat% 60000000070000,prismNat% 60000000070001,prismNat% 60000000070002,prismNat% 60000000070003,prismNat% 60000000070004,prismNat% 60000000070005,prismNat% 60000000070006,prismNat% 60000000070007,prismNat% 60000000070008,prismNat% 60000000070009,prismNat% 60000000070010,prismNat% 60000000070011,prismNat% 60000000070012,prismNat% 60000000070013,prismNat% 60000000070014,prismNat% 60000000070015,prismNat% 60000000070016,prismNat% 60000000070017,prismNat% 60000000070018,prismNat% 60000000070019,prismNat% 60000000070020,prismNat% 60000000070021,prismNat% 60000000070022,prismNat% 60000000070023]
def mass_1_0_24 : Int := Stream.word (prismNat% 60001071000024)
theorem proved_1_0_24 : Run g1 (trace g1 (zeros base)) base cols_1_0_24 mass_1_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_24
end
end Thomson.Prism.Route.B7.Side60
