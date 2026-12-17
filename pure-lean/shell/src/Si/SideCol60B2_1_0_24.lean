import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side60
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_1_0_24 : List Nat := [prismNat% 60000000020000,prismNat% 60000000020001,prismNat% 60000000020002,prismNat% 60000000020003,prismNat% 60000000020004,prismNat% 60000000020005,prismNat% 60000000020006,prismNat% 60000000020007,prismNat% 60000000020008,prismNat% 60000000020009,prismNat% 60000000020010,prismNat% 60000000020011,prismNat% 60000000020012,prismNat% 60000000020013,prismNat% 60000000020014,prismNat% 60000000020015,prismNat% 60000000020016,prismNat% 60000000020017,prismNat% 60000000020018,prismNat% 60000000020019,prismNat% 60000000020020,prismNat% 60000000020021,prismNat% 60000000020022,prismNat% 60000000020023]
def mass_1_0_24 : Int := Stream.word (prismNat% 60001021000024)
theorem proved_1_0_24 : Run g1 (trace g1 (zeros base)) base cols_1_0_24 mass_1_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_1_0_24
end
end Thomson.Prism.Route.B2.Side60
