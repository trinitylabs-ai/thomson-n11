import PrismLayout2
import PrismNarrow
namespace Thomson.Prism.Route.B2.Side67
noncomputable section
set_option maxRecDepth 9400
set_option maxHeartbeats 6000000
def cols_2_0_24 : List Nat := [prismNat% 67000000020000,prismNat% 67000000020001,prismNat% 67000000020002,prismNat% 67000000020003,prismNat% 67000000020004,prismNat% 67000000020005,prismNat% 67000000020006,prismNat% 67000000020007,prismNat% 67000000020008,prismNat% 67000000020009,prismNat% 67000000020010,prismNat% 67000000020011,prismNat% 67000000020012,prismNat% 67000000020013,prismNat% 67000000020014,prismNat% 67000000020015,prismNat% 67000000020016,prismNat% 67000000020017,prismNat% 67000000020018,prismNat% 67000000020019,prismNat% 67000000020020,prismNat% 67000000020021,prismNat% 67000000020022,prismNat% 67000000020023]
def mass_2_0_24 : Int := Stream.word (prismNat% 67001022000024)
theorem proved_2_0_24 : Run g2 (trace g2 (zeros base)) base cols_2_0_24 mass_2_0_24 := by
  constructor
  · decide +kernel
  · decide +kernel
#print axioms proved_2_0_24
end
end Thomson.Prism.Route.B2.Side67
